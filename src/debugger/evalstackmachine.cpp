// Copyright (c) 2021-2025 Samsung Electronics Co., Ltd.
// Copyright (c) 2026 Mikhail Kurinnoi
// Distributed under the MIT License.
// See the LICENSE file in the project root for more information.

#include "debugger/evalstackmachine.h"
#include "debugger/evaluation/primitivetypes/types.h"
#include "debugger/evaluation/evalexec.h"
#include "debugger/valueprint.h"
#include "expressionparser/helpers.h"
#include "expressionparser/parser.h"
#include "metadata/helpers.h"
#include "utils/hresult.h"
#include "utils/logger.h"
#include "utils/utf.h"
#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iterator>
#include <sstream>
#include <unordered_set>
#include <vector>
#include <utility>

namespace dncdbg
{

namespace
{

void ReplaceAllSubstring(std::string &str, const std::string &from, const std::string &to)
{
    size_t start = 0;
    while (true)
    {
        start = str.find(from, start);
        if (start == std::string::npos)
        {
            break;
        }

        str.replace(start, from.length(), to);
        start += from.length();
    }
}

void ReplaceInternalNames(std::string &expression, bool restore = false)
{
    // TODO more internal names should be added (see internal variables supported by MSVS C# debugger)
    static const std::vector<std::pair<std::string, std::string>> internalNamesMap{
        {"$exception", "__INTERNAL_DNCDBG_EXCEPTION_VARIABLE"},
        {"$pid", "__INTERNAL_DNCDBG_PID_VARIABLE"},
        {"$tid", "__INTERNAL_DNCDBG_TID_VARIABLE"}
    };

    for (const auto &[internalVariable, tmpReplacement] : internalNamesMap)
    {
        if (restore)
        {
            ReplaceAllSubstring(expression, tmpReplacement, internalVariable);
        }
        else
        {
            ReplaceAllSubstring(expression, internalVariable, tmpReplacement);
        }
    }
}

HRESULT CreateBooleanValue(ICorDebugThread *pThread, ICorDebugValue **ppValue, bool setToTrue)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugEval> trEval;
    IfFailRet(pThread->CreateEval(&trEval));
    IfFailRet(trEval->CreateValue(ELEMENT_TYPE_BOOLEAN, nullptr, ppValue));

    if (!setToTrue)
    {
        return S_OK;
    }

#ifdef DEBUG_INTERNAL_TESTS
    uint32_t cbSize = 0;
    IfFailRet((*ppValue)->GetSize(&cbSize));
    assert(cbSize == 1);
#endif // DEBUG_INTERNAL_TESTS
    uint8_t boolValue = 0;

    ToRelease<ICorDebugGenericValue> trGenValue;
    IfFailRet((*ppValue)->QueryInterface(IID_ICorDebugGenericValue, reinterpret_cast<void **>(&trGenValue)));
    boolValue = 1; // TRUE
    return trGenValue->SetValue(static_cast<void *>(&boolValue));
}

HRESULT CreateNullValue(ICorDebugThread *pThread, ICorDebugValue **ppValue)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugEval> trEval;
    IfFailRet(pThread->CreateEval(&trEval));
    // ICorDebugEval::CreateValue
    // If the value of elementType is ELEMENT_TYPE_CLASS, you get an "ICorDebugReferenceValue" (returned in ppValue)
    // representing the null object reference. You can use this object to pass null to a function evaluation that has
    // object reference parameters. You cannot set the ICorDebugValue to anything; it always remains null.
    return trEval->CreateValue(ELEMENT_TYPE_CLASS, nullptr, ppValue);
}

// Mirrors CreateBooleanValue above, for Count()'s int result.
HRESULT CreateInt32Value(ICorDebugThread *pThread, int32_t value, ICorDebugValue **ppValue)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugEval> trEval;
    IfFailRet(pThread->CreateEval(&trEval));
    IfFailRet(trEval->CreateValue(ELEMENT_TYPE_I4, nullptr, ppValue));

    ToRelease<ICorDebugGenericValue> trGenValue;
    IfFailRet((*ppValue)->QueryInterface(IID_ICorDebugGenericValue, reinterpret_cast<void **>(&trGenValue)));
    return trGenValue->SetValue(static_cast<void *>(&value));
}

// Extracts a bool from the (boxed or unboxed) result of evaluating a
// lambda predicate body.
HRESULT ExtractBoolValue(ICorDebugValue *pValue, bool &result)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trDeref;
    BOOL isNull = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pValue, &trDeref, &isNull));
    if (isNull == TRUE || trDeref == nullptr)
    {
        return E_INVALIDARG;
    }

    ToRelease<ICorDebugGenericValue> trGenValue;
    IfFailRet(trDeref->QueryInterface(IID_ICorDebugGenericValue, reinterpret_cast<void **>(&trGenValue)));
    uint8_t boolValue = 0;
    IfFailRet(trGenValue->GetValue(static_cast<void *>(&boolValue)));
    result = boolValue != 0;
    return S_OK;
}

// Handles Any/All/Count/First/Where/Select/SelectMany when called with a
// single lambda argument (see the lambda_expression parser handler and
// the LambdaExpression stack-entry marker above) instead of the normal
// WalkMethods/WalkExtensionMethods dispatch in InvocationExpression, which
// can't work here -- there's no real .NET delegate to func-eval against.
// Iterates the receiver array's elements (the same ICorDebugArrayValue
// walk Evaluator::WalkMembers uses for array display) and re-evaluates the
// lambda's (already parameter-stripped, see StripLambdaParameterReferences
// in parser.cpp) body once per element via a recursive EvaluateExpression
// call with pForcedThisValue bound to that element.
//
// Each element potentially costs one real func-eval (the lambda body,
// e.g. a record auto-property getter), and every func-eval risks
// EvalWaiter's timeout-then-failed-abort path, which on CoreCLR can
// corrupt the whole debuggee process for the rest of the session, not
// just this expression (see EvalWaiter::WaitEvalResult). Cap how many
// elements either function will walk so a huge collection can't turn one
// QuickWatch expression into hundreds of chances to hit that.
constexpr uint32_t kMaxLambdaMethodElements = 200;

// OrderByDescending/ThenBy/GroupBy/etc aren't handled here yet -- Where,
// Select, SelectMany, and OrderBy (see EvaluateLinqWhereMethod/
// EvaluateLinqSelectMethod/EvaluateLinqSelectManyMethod/
// EvaluateLinqOrderByMethod below) cover a same-typed filter, a
// differently-typed projection, a flattened concatenation of per-element
// sub-sequences, and a same-typed reordering by a per-element key;
// GroupBy needs actual grouping semantics (multiple output groups, not
// one flat sequence), which is a different kind of new ground.
HRESULT EvaluateLinqPredicateMethod(const std::string &funcName, const std::string &lambdaBody,
                                    ICorDebugValue *pReceiver, EvalStackEntry &resultEntry,
                                    std::string &output, EvalData &ed)
{
    static const std::unordered_set<std::string> supportedMethods{"Any", "All", "Count", "First"};
    if (supportedMethods.find(funcName) == supportedMethods.end())
    {
        output = "error: '" + funcName +
                 "' with a lambda argument is not supported (only Any/All/Count/First on an array are, for now)";
        return E_NOTIMPL;
    }

    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trDerefReceiver;
    BOOL isNull = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiver, &isNull));
    if (isNull == TRUE || trDerefReceiver == nullptr)
    {
        output = "error: Object reference not set to an instance of an object";
        return E_INVALIDARG;
    }

    ToRelease<ICorDebugArrayValue> trArrayValue;
    if (FAILED(trDerefReceiver->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValue))))
    {
        output = "error: '" + funcName + "' with a lambda argument is only supported on arrays";
        return E_NOTIMPL;
    }

    uint32_t cElements = 0;
    IfFailRet(trArrayValue->GetCount(&cElements));

    if (cElements > kMaxLambdaMethodElements)
    {
        output = "error: '" + funcName + "' with a lambda argument supports at most " +
                 std::to_string(kMaxLambdaMethodElements) + " elements (collection has " +
                 std::to_string(cElements) + "); each element costs a real func-eval and a timed-out "
                 "eval can corrupt the debug session";
        return E_NOTIMPL;
    }

    uint32_t matchCount = 0;
    bool allTrue = true;
    bool anyTrue = false;
    ToRelease<ICorDebugValue> trFirstMatch;

    // EvaluateExpression() mutates the shared EvalData (m_evalData) it's
    // called through -- in particular pForcedThisValue -- rather than
    // taking a private copy per call. Save/restore around the loop so a
    // chained expression evaluated after this one returns (e.g. a
    // trailing .Count() call chained onto this method) doesn't see a
    // stale forced-this left over from the last element iterated here.
    ICorDebugValue *const savedForcedThisValue = ed.pForcedThisValue;

    for (uint32_t i = 0; i < cElements && Status == S_OK; ++i)
    {
        // Re-dereference pReceiver (a stable handle -- unlike values
        // derived from it, it stays valid across func-evals) fresh each
        // iteration instead of reusing trArrayValue from before the loop:
        // evaluating the lambda body below invokes a real func-eval
        // (property getters, e.g. an auto-generated getter for a record's
        // primary-constructor property, aren't fields -- accessing one is
        // a method call), and that can neuter values obtained before it,
        // including the array value itself, not just its individual
        // elements. Same reason Evaluator::WalkMembers's own field-getter
        // callbacks re-acquire
        // from their input pointer on every iteration instead of reusing
        // one obtained before an earlier eval in the same walk.
        ToRelease<ICorDebugValue> trDerefReceiverIter;
        BOOL isNullIter = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverIter, &isNullIter)) ||
            isNullIter == TRUE || trDerefReceiverIter == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueIter;
        if (FAILED(Status = trDerefReceiverIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueIter))))
        {
            break;
        }

        ToRelease<ICorDebugValue> trElement;
        if (FAILED(Status = trArrayValueIter->GetElementAtPosition(i, &trElement)))
        {
            break;
        }

        ToRelease<ICorDebugValue> trPredicateResult;
        std::string evalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trElement.GetPtr(), &trPredicateResult, evalOutput);
        if (FAILED(Status))
        {
            output = evalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for element " + std::to_string(i))
                : evalOutput;
            break;
        }

        bool predicateValue = false;
        if (FAILED(Status = ExtractBoolValue(trPredicateResult, predicateValue)))
        {
            output = "error: lambda body '" + lambdaBody + "' did not evaluate to a bool";
            break;
        }

        if (predicateValue)
        {
            ++matchCount;
            anyTrue = true;
            if (trFirstMatch == nullptr)
            {
                trFirstMatch = trElement.Detach();
            }
            if (funcName == "Any" || funcName == "First")
            {
                break; // Short-circuit, matches real LINQ semantics.
            }
        }
        else
        {
            allTrue = false;
            if (funcName == "All")
            {
                break; // Short-circuit.
            }
        }
    }

    ed.pForcedThisValue = savedForcedThisValue;
    IfFailRet(Status);

    if (funcName == "Any")
    {
        return CreateBooleanValue(ed.pThread, &resultEntry.trValue, anyTrue);
    }
    if (funcName == "All")
    {
        return CreateBooleanValue(ed.pThread, &resultEntry.trValue, allTrue);
    }
    if (funcName == "Count")
    {
        return CreateInt32Value(ed.pThread, static_cast<int32_t>(matchCount), &resultEntry.trValue);
    }
    // First
    if (trFirstMatch == nullptr)
    {
        output = "error: Sequence contains no matching element";
        return E_FAIL;
    }
    resultEntry.trValue = trFirstMatch.Detach();
    return S_OK;
}

HRESULT GetFrontStackEntryValue(ICorDebugValue **ppResultValue, std::unique_ptr<Evaluator::SetterData> *resultSetterData,
                                std::list<EvalStackEntry> &evalStack, EvalData &ed, std::string &output)
{
    HRESULT Status = S_OK;
    Evaluator::SetterData *inputPropertyData = nullptr;
    if (evalStack.front().editable)
    {
        inputPropertyData = evalStack.front().setterData.get();
    }
    else
    {
        resultSetterData = nullptr;
    }

    ICorDebugValue *pForcedThisValue = evalStack.front().trValue == nullptr ? ed.pForcedThisValue : evalStack.front().trValue;
    if (FAILED(Status = ed.pEvaluator->ResolveIdentifiers(ed.pThread, ed.frameLevel, pForcedThisValue, inputPropertyData,
                                                          evalStack.front().identifiers, ed.specifier,
                                                          ppResultValue, resultSetterData, nullptr)) &&
        !evalStack.front().identifiers.empty())
    {
        std::ostringstream ss;
        for (size_t i = 0; i < evalStack.front().identifiers.size(); i++)
        {
            if (i != 0)
            {
                ss << ".";
            }
            ss << evalStack.front().identifiers.at(i);
        }
        output = "error: The name '" + ss.str() + "' does not exist in the current context";
    }

    return Status;
}

HRESULT GetFrontStackEntryType(ICorDebugType **ppResultType, std::list<EvalStackEntry> &evalStack, EvalData &ed,
                               std::string &output)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trValue;
    ICorDebugValue *pForcedThisValue = evalStack.front().trValue == nullptr ? ed.pForcedThisValue : evalStack.front().trValue;
    if ((FAILED(Status = ed.pEvaluator->ResolveIdentifiers(ed.pThread, ed.frameLevel, pForcedThisValue,
                                                           nullptr, evalStack.front().identifiers,
                                                           ed.specifier, &trValue, nullptr, ppResultType)) &&
         !evalStack.front().identifiers.empty()) ||
        (trValue != nullptr))
    {
        std::ostringstream ss;
        for (size_t i = 0; i < evalStack.front().identifiers.size(); i++)
        {
            if (i != 0)
            {
                ss << ".";
            }
            ss << evalStack.front().identifiers.at(i);
        }
        if (trValue == nullptr)
        {
            output = "error: The type or namespace name '" + ss.str() + "' couldn't be found";
        }
        else
        {
            output = "error: '" + ss.str() + "' is a variable but is used like a type";
        }
        if (SUCCEEDED(Status))
        {
            Status = E_FAIL;
        }
    }

    return Status;
}

HRESULT GetArgData(ICorDebugValue *pTypeValue, std::string &metadataTypeName, CorElementType &elemType)
{
    HRESULT Status = S_OK;
    IfFailRet(pTypeValue->GetType(&elemType));
    if (elemType == ELEMENT_TYPE_CLASS || elemType == ELEMENT_TYPE_VALUETYPE ||
        elemType == ELEMENT_TYPE_SZARRAY || elemType == ELEMENT_TYPE_ARRAY)
    {
        ToRelease<ICorDebugValue2> trTypeValue2;
        IfFailRet(pTypeValue->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trTypeValue2)));
        ToRelease<ICorDebugType> trType;
        IfFailRet(trTypeValue2->GetExactType(&trType));
        IfFailRet(MetadataHelpers::GetFQMDTypeNameByICorType(trType, metadataTypeName));
    }
    return S_OK;
};

HRESULT CallUnaryOperator(const std::string &opName, ICorDebugValue *pValue, ICorDebugValue **pResultValue, EvalData &ed)
{
    HRESULT Status = S_OK;
    std::string metadataTypeName;
    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(GetArgData(pValue, metadataTypeName, elemType));

    ToRelease<ICorDebugFunction> trFunc;
    IfFailRet(Evaluator::WalkMethods(pValue, true,
        [&](bool isStatic, const std::string &methodName, Evaluator::ReturnElementType &,
            std::vector<SigElementType> &methodArgs, const Evaluator::GetFunctionCallback &getFunction) -> HRESULT
        {
            if (!isStatic || methodArgs.size() != 1 || opName != methodName ||
                elemType != methodArgs.at(0).elemType || metadataTypeName != methodArgs.at(0).metadataTypeName)
            {
                return S_OK; // Return with success to continue walk.
            }

            IfFailRet(getFunction(&trFunc));

            return S_CAN_EXIT; // Fast exit from the loop.
        }));

    if (trFunc == nullptr)
    {
        return E_FAIL;
    }

    return ed.pEvalExec->CallFunction(ed.pThread, trFunc, nullptr, nullptr, &pValue,
                                      1, ed.specifier, pResultValue);
}

HRESULT CallCastOperator(const std::string &opName, ICorDebugValue *pValue, CorElementType elemRetType,
                         const std::string &typeRetName, ICorDebugValue *pTypeValue, ICorDebugValue **pResultValue, EvalData &ed)
{
    HRESULT Status = S_OK;
    std::string typeName;
    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(GetArgData(pTypeValue, typeName, elemType));

    ToRelease<ICorDebugFunction> trFunc;
    IfFailRet(Evaluator::WalkMethods(pValue, true,
        [&](bool isStatic, const std::string &methodName, Evaluator::ReturnElementType &methodRet,
            std::vector<SigElementType> &methodArgs, const Evaluator::GetFunctionCallback &getFunction) -> HRESULT
        {
            if (!isStatic || methodArgs.size() != 1 || opName != methodName ||
                elemRetType != methodRet.elemType || typeRetName != methodRet.metadataTypeName ||
                elemType != methodArgs.at(0).elemType || typeName != methodArgs.at(0).metadataTypeName)
            {
                return S_OK; // Return with success to continue walk.
            }

            IfFailRet(getFunction(&trFunc));

            return S_CAN_EXIT; // Fast exit from the loop.
        }));

    if (trFunc == nullptr)
    {
        return E_FAIL;
    }

    return ed.pEvalExec->CallFunction(ed.pThread, trFunc, nullptr, nullptr, &pTypeValue,
                                      1, ed.specifier, pResultValue);
}

HRESULT CallCastOperator(const std::string &opName, ICorDebugValue *pValue, ICorDebugValue *pTypeRetValue,
                         ICorDebugValue *pTypeValue, ICorDebugValue **pResultValue, EvalData &ed)
{
    HRESULT Status = S_OK;
    std::string typeRetName;
    CorElementType elemRetType = ELEMENT_TYPE_MAX;
    IfFailRet(GetArgData(pTypeRetValue, typeRetName, elemRetType));

    return CallCastOperator(opName, pValue, elemRetType, typeRetName, pTypeValue, pResultValue, ed);
}

HRESULT GetRealValueWithType(ICorDebugValue *pValue, ICorDebugValue **ppResultValue, CorElementType *pElemType = nullptr)
{
    HRESULT Status = S_OK;
    // Dereference and unbox value, since we need real value.
    ToRelease<ICorDebugValue> trRealValue;
    IfFailRet(DereferenceAndUnboxValue(pValue, &trRealValue));
    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(trRealValue->GetType(&elemType));
    // Note, in case of class (string is class), we must use reference instead.
    if (elemType == ELEMENT_TYPE_STRING || elemType == ELEMENT_TYPE_CLASS)
    {
        pValue->AddRef();
        *ppResultValue = pValue;
        if (pElemType != nullptr)
        {
            *pElemType = elemType;
        }
    }
    else
    {
        *ppResultValue = trRealValue.Detach();
        if (pElemType != nullptr)
        {
            *pElemType = elemType;
        }
    }

    return S_OK;
}

HRESULT CopyValue(ICorDebugValue *pSrcValue, ICorDebugValue *pDstValue, CorElementType elemTypeSrc, CorElementType elemTypeDst)
{
    if (elemTypeSrc != elemTypeDst)
    {
        return E_INVALIDARG;
    }

    HRESULT Status = S_OK;
    // Change address.
    if (elemTypeDst == ELEMENT_TYPE_STRING || elemTypeDst == ELEMENT_TYPE_CLASS)
    {
        ToRelease<ICorDebugReferenceValue> trRefNew;
        IfFailRet(pSrcValue->QueryInterface(IID_ICorDebugReferenceValue, reinterpret_cast<void **>(&trRefNew)));
        ToRelease<ICorDebugReferenceValue> trRefOld;
        IfFailRet(pDstValue->QueryInterface(IID_ICorDebugReferenceValue, reinterpret_cast<void **>(&trRefOld)));

        CORDB_ADDRESS addr = 0;
        IfFailRet(trRefNew->GetValue(&addr));
        return trRefOld->SetValue(addr);
    }

    // Copy data.
    if (PrimitiveTypes::IsPrimitiveType(elemTypeDst) ||
        elemTypeDst == ELEMENT_TYPE_VALUETYPE)
    {
        uint32_t cbSize = 0;
        IfFailRet(pSrcValue->GetSize(&cbSize));
        std::vector<uint8_t> elemValue(cbSize, 0);

        ToRelease<ICorDebugGenericValue> trGenericValue;
        IfFailRet(pSrcValue->QueryInterface(IID_ICorDebugGenericValue, reinterpret_cast<void **>(&trGenericValue)));
        IfFailRet(trGenericValue->GetValue(static_cast<void *>(elemValue.data())));

        trGenericValue.Free();
        IfFailRet(pDstValue->QueryInterface(IID_ICorDebugGenericValue, reinterpret_cast<void **>(&trGenericValue)));
        return trGenericValue->SetValue(elemValue.data());
    }

    return E_NOTIMPL;
}

// ICorDebugEval2::NewParameterizedArray's func-eval result needs
// *reference* dereferencing to reach the actual array object, but not the
// value-type *unboxing* the general-purpose DereferenceAndUnboxValue
// (evalhelpers.cpp) also does -- that function is used in ~15 other
// places for genuine scalar unboxing (e.g. reading a boxed primitive),
// and there's no reason to assume its unboxing behavior is wrong there
// just because it's not what's wanted for resolving an array func-eval
// result specifically. Follows ICorDebugReferenceValue only, stopping at
// the first non-reference value reached -- for a real array reference
// that's exactly the array object.
//
// This alone doesn't guarantee the result actually *is* an array, though:
// confirmed live, NewParameterizedArray can fail internally (as a thrown
// exception inside the debuggee, not a failed HRESULT -- from
// EvalWaiter::WaitEvalResult's perspective the eval genuinely completed,
// just by throwing rather than returning normally, so it reports S_OK
// either way) for any non-primitive value-type element type (confirmed
// across DateOnly, Guid, TimeSpan, and a plain user-defined struct -- not
// specific to one type). The thrown exception is a
// System.ArgumentOutOfRangeException, and it isn't a type-loading issue:
// forcing the element type to load first via
// ICorDebugEval2::NewParameterizedObjectNoConstructor doesn't prevent it,
// and asking NewParameterizedArray to construct an array type that
// already has a live instance elsewhere in the process (built by normal,
// non-func-eval program execution) fails identically. This looks like a
// genuine limitation in NewParameterizedArray's own CoreCLR/mscordbi
// implementation for non-primitive value-type array elements, not
// something fixable from dncdbg's side -- no public dotnet/runtime issue
// found describing it. Callers must still verify the dereferenced result
// actually exposes ICorDebugArrayValue before trusting it -- see the two
// call sites below.
HRESULT DereferenceArrayEvalResult(ICorDebugValue *pValue, ICorDebugValue **ppOutputValue, BOOL *pIsNull)
{
    *ppOutputValue = nullptr;
    if (pIsNull != nullptr)
    {
        *pIsNull = FALSE;
    }

    pValue->AddRef();
    ToRelease<ICorDebugValue> trCurrentValue(pValue);
    HRESULT Status = S_OK;

    while (true)
    {
        ToRelease<ICorDebugReferenceValue> trReferenceValue;
        if (FAILED(trCurrentValue->QueryInterface(IID_ICorDebugReferenceValue, reinterpret_cast<void **>(&trReferenceValue))))
        {
            break;
        }

        BOOL isNull = FALSE;
        IfFailRet(trReferenceValue->IsNull(&isNull));
        if (isNull == TRUE)
        {
            if (pIsNull != nullptr)
            {
                *pIsNull = TRUE;
            }
            break;
        }

        ToRelease<ICorDebugValue> trDereferencedValue;
        IfFailRet(trReferenceValue->Dereference(&trDereferencedValue));
        trCurrentValue = trDereferencedValue.Detach();
    }

    *ppOutputValue = trCurrentValue.Detach();
    return S_OK;
}

// Where, alongside EvaluateLinqPredicateMethod above (same lambda-argument
// dispatch, same per-element re-evaluation of the lambda body). Unlike
// Any/All/Count/First, the result isn't a scalar -- it's a new sequence,
// so this materializes a real array on the debuggee heap
// (ICorDebugEval2::NewParameterizedArray, via EvalExec::NewArray) sized to
// the match count and copies matching elements into it.
//
// Two passes rather than one: pass 1 evaluates the predicate per element
// and records only *indices*, not the ICorDebugValue elements themselves
// -- each predicate evaluation is a func-eval that can neuter previously-
// held values (see EvaluateLinqPredicateMethod's re-dereference comment),
// so holding onto matched elements across the loop the way a naive filter
// would isn't safe. Pass 2 runs after all per-element func-evals (and the
// one func-eval to create the destination array) are done, re-fetches
// each matching element fresh from the receiver, and copies it into the
// new array via CopyValue -- GetElementAtPosition and CopyValue's
// SetValue calls are plain debuggee memory reads/writes, not func-evals,
// so nothing in pass 2 can neuter anything else in pass 2.
HRESULT EvaluateLinqWhereMethod(const std::string &lambdaBody, ICorDebugValue *pReceiver,
                                EvalStackEntry &resultEntry, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trDerefReceiver;
    BOOL isNull = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiver, &isNull));
    if (isNull == TRUE || trDerefReceiver == nullptr)
    {
        output = "error: Object reference not set to an instance of an object";
        return E_INVALIDARG;
    }

    ToRelease<ICorDebugArrayValue> trArrayValue;
    if (FAILED(trDerefReceiver->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValue))))
    {
        output = "error: 'Where' with a lambda argument is only supported on arrays";
        return E_NOTIMPL;
    }

    uint32_t cElements = 0;
    IfFailRet(trArrayValue->GetCount(&cElements));
    if (cElements > kMaxLambdaMethodElements)
    {
        output = "error: 'Where' with a lambda argument supports at most " +
                 std::to_string(kMaxLambdaMethodElements) + " elements (collection has " +
                 std::to_string(cElements) + "); each element costs a real func-eval and a timed-out "
                 "eval can corrupt the debug session";
        return E_NOTIMPL;
    }

    // Element type for the destination array, queried once up front from
    // the receiver's own exact type. ICorDebugType is type-system
    // metadata, not a runtime value tied to a particular eval/GC
    // generation, so (unlike ICorDebugValue) it's safe to hold across the
    // predicate loop's func-evals below.
    //
    // QI for ICorDebugValue2 specifically off trArrayValue (the
    // ICorDebugArrayValue-typed pointer), not off trDerefReceiver (the
    // plain ICorDebugValue-typed one) -- valueprint.cpp's PrintArrayValue
    // does the same for the identical GetExactType/GetFirstTypeParameter
    // lookup, and empirically (confirmed live) QI'ing from the base
    // ICorDebugValue pointer instead fails with E_NOINTERFACE here, even
    // though both pointers refer to the same underlying array object --
    // netcoredbg's ICorDebugValue implementations don't appear to honor
    // COM's identity-of-interfaces rule (QueryInterface from any interface
    // on an object should reach the same set of interfaces) for this pair.
    ToRelease<ICorDebugValue2> trReceiverValue2;
    IfFailRet(trArrayValue->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trReceiverValue2)));
    ToRelease<ICorDebugType> trArrayType;
    IfFailRet(trReceiverValue2->GetExactType(&trArrayType));
    ToRelease<ICorDebugType> trElementType;
    IfFailRet(trArrayType->GetFirstTypeParameter(&trElementType));

    std::vector<uint32_t> matchingIndices;

    // See EvaluateLinqPredicateMethod for why this needs saving/restoring.
    ICorDebugValue *const savedForcedThisValue = ed.pForcedThisValue;

    for (uint32_t i = 0; i < cElements && Status == S_OK; ++i)
    {
        // Re-dereference fresh each iteration -- see EvaluateLinqPredicateMethod.
        ToRelease<ICorDebugValue> trDerefReceiverIter;
        BOOL isNullIter = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverIter, &isNullIter)) ||
            isNullIter == TRUE || trDerefReceiverIter == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueIter;
        if (FAILED(Status = trDerefReceiverIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueIter))))
        {
            break;
        }

        ToRelease<ICorDebugValue> trElement;
        if (FAILED(Status = trArrayValueIter->GetElementAtPosition(i, &trElement)))
        {
            break;
        }

        ToRelease<ICorDebugValue> trPredicateResult;
        std::string evalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trElement.GetPtr(), &trPredicateResult, evalOutput);
        if (FAILED(Status))
        {
            output = evalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for element " + std::to_string(i))
                : evalOutput;
            break;
        }

        bool predicateValue = false;
        if (FAILED(Status = ExtractBoolValue(trPredicateResult, predicateValue)))
        {
            output = "error: lambda body '" + lambdaBody + "' did not evaluate to a bool";
            break;
        }

        if (predicateValue)
        {
            matchingIndices.push_back(i);
        }
    }

    ed.pForcedThisValue = savedForcedThisValue;
    IfFailRet(Status);

#ifdef BIT64
    assert(matchingIndices.size() <= static_cast<size_t>(std::numeric_limits<uint32_t>::max()));
#endif
    ToRelease<ICorDebugValue> trNewArrayValue;
    IfFailRet(ed.pEvalExec->NewArray(ed.pThread, trElementType, static_cast<uint32_t>(matchingIndices.size()), &trNewArrayValue));

    // The func-eval result is an object reference, same as any other
    // reference-typed func-eval result (e.g. a receiver identifier before
    // DereferenceAndUnboxValue at the top of this function) -- it doesn't
    // expose ICorDebugArrayValue directly until dereferenced. Uses the
    // narrower DereferenceArrayEvalResult (reference-only, no unboxing)
    // rather than the general DereferenceAndUnboxValue -- see that
    // function's comment above for why.
    ToRelease<ICorDebugValue> trDerefNewArrayValue;
    BOOL isNullNewArray = FALSE;
    IfFailRet(DereferenceArrayEvalResult(trNewArrayValue, &trDerefNewArrayValue, &isNullNewArray));
    if (isNullNewArray == TRUE || trDerefNewArrayValue == nullptr)
    {
        output = "error: failed to create the result array";
        return E_UNEXPECTED;
    }

    // See DereferenceArrayEvalResult's comment above: array creation for
    // a non-primitive value-type element type can fail internally in a
    // way that still reports eval success, so this can't be assumed to
    // always succeed just because everything up to here did.
    ToRelease<ICorDebugArrayValue> trNewArray;
    if (FAILED(trDerefNewArrayValue->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trNewArray))))
    {
        output = "error: 'Where' with a lambda argument could not create the result array for this "
                 "element type (this can happen for non-primitive value types)";
        return E_NOTIMPL;
    }

    // Single fresh re-dereference here (not per-iteration like the
    // predicate loop above): nothing in this loop -- GetElementAtPosition,
    // CopyValue -- is a func-eval, so nothing here can neuter it mid-loop.
    // It only needs to be fresh relative to the NewArray call just above,
    // which is the one func-eval since the predicate loop finished.
    ToRelease<ICorDebugValue> trDerefReceiverCopy;
    BOOL isNullCopy = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiverCopy, &isNullCopy));
    if (isNullCopy == TRUE || trDerefReceiverCopy == nullptr)
    {
        output = "error: Object reference not set to an instance of an object";
        return E_INVALIDARG;
    }
    ToRelease<ICorDebugArrayValue> trArrayValueCopy;
    IfFailRet(trDerefReceiverCopy->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueCopy)));

    for (size_t j = 0; j < matchingIndices.size(); ++j)
    {
        ToRelease<ICorDebugValue> trSrcElement;
        IfFailRet(trArrayValueCopy->GetElementAtPosition(matchingIndices.at(j), &trSrcElement));

        ToRelease<ICorDebugValue> trDstElement;
        IfFailRet(trNewArray->GetElementAtPosition(static_cast<uint32_t>(j), &trDstElement));

        CorElementType elemTypeSrc = ELEMENT_TYPE_MAX;
        IfFailRet(trSrcElement->GetType(&elemTypeSrc));
        CorElementType elemTypeDst = ELEMENT_TYPE_MAX;
        IfFailRet(trDstElement->GetType(&elemTypeDst));

        IfFailRet(CopyValue(trSrcElement, trDstElement, elemTypeSrc, elemTypeDst));
    }

    resultEntry.trValue = trNewArrayValue.Detach();
    return S_OK;
}

// Select, alongside EvaluateLinqWhereMethod above. Unlike Where, every
// source element produces a destination element (no filtering, same
// length in and out), and -- the harder part -- the destination element
// type is the lambda body's *projection* type (e.g. a lambda body that
// reads a string-typed member projects a class-element array to a
// string[]), not the source array's own element type Where reuses.
//
// There's no static type system here to ask "what does this lambda body
// return" without evaluating it, so that type is discovered by evaluating
// the projection for element 0 -- a throwaway probe evaluation, its
// result discarded once its ICorDebugType is read via GetExactType()
// (itself not a func-eval, so the probe result isn't at risk from that
// call specifically) -- then used to create the destination array.
// Creating the array is *itself* a func-eval, though, which neuters the
// probe result exactly like every other previously-held value in this
// file, so element 0 gets projected a second time in the main fill loop
// below along with every other element, rather than trying to reuse it.
// A minor, deliberate inefficiency (one redundant func-eval) in exchange
// for reusing the same neuter-safe fresh-fetch-every-iteration pattern
// for every element uniformly instead of special-casing element 0 in the
// fill loop too.
//
// The fill loop itself re-dereferences *two* previously-obtained values
// fresh every iteration, not just the receiver like Where's predicate
// loop does: the destination array too, via the same
// DereferenceArrayEvalResult(trNewArrayValue, ...) pattern used once
// (outside any loop) in EvaluateLinqWhereMethod -- there, safe to do
// only once because nothing between that point and the copy loop is a
// func-eval; here, the projection is evaluated (a func-eval) once per
// iteration *before* the destination array is touched that same
// iteration, so without re-dereferencing it fresh each time the second
// iteration's projection eval would neuter the array reference obtained
// during the first.
HRESULT EvaluateLinqSelectMethod(const std::string &lambdaBody, ICorDebugValue *pReceiver,
                                 EvalStackEntry &resultEntry, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trDerefReceiver;
    BOOL isNull = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiver, &isNull));
    if (isNull == TRUE || trDerefReceiver == nullptr)
    {
        output = "error: Object reference not set to an instance of an object";
        return E_INVALIDARG;
    }

    ToRelease<ICorDebugArrayValue> trArrayValue;
    if (FAILED(trDerefReceiver->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValue))))
    {
        output = "error: 'Select' with a lambda argument is only supported on arrays";
        return E_NOTIMPL;
    }

    uint32_t cElements = 0;
    IfFailRet(trArrayValue->GetCount(&cElements));
    if (cElements > kMaxLambdaMethodElements)
    {
        output = "error: 'Select' with a lambda argument supports at most " +
                 std::to_string(kMaxLambdaMethodElements) + " elements (collection has " +
                 std::to_string(cElements) + "); each element costs a real func-eval and a timed-out "
                 "eval can corrupt the debug session";
        return E_NOTIMPL;
    }
    if (cElements == 0)
    {
        // Nothing to probe a projection type from, and this evaluator has
        // no static type system to fall back on -- rather than guessing
        // (e.g. defaulting to object[]), fail clearly.
        output = "error: 'Select' with a lambda argument on an empty sequence is not supported "
                 "(cannot determine the result element type without at least one element)";
        return E_NOTIMPL;
    }

    ICorDebugValue *const savedForcedThisValue = ed.pForcedThisValue;

    // Probe: evaluate the projection for element 0 purely to discover its
    // ICorDebugType. The value itself is discarded (trProbeResult goes
    // out of scope at the end of this block) -- it will very likely be
    // neutered by the NewArray call below anyway, and is re-computed for
    // real in the fill loop.
    ToRelease<ICorDebugType> trElementType;
    {
        ToRelease<ICorDebugValue> trProbeElement;
        if (FAILED(Status = trArrayValue->GetElementAtPosition(0, &trProbeElement)))
        {
            ed.pForcedThisValue = savedForcedThisValue;
            return Status;
        }

        ToRelease<ICorDebugValue> trProbeResult;
        std::string evalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trProbeElement.GetPtr(), &trProbeResult, evalOutput);
        ed.pForcedThisValue = savedForcedThisValue;
        if (FAILED(Status))
        {
            output = evalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for element 0")
                : evalOutput;
            return Status;
        }

        ToRelease<ICorDebugValue2> trProbeResultValue2;
        IfFailRet(trProbeResult->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trProbeResultValue2)));
        IfFailRet(trProbeResultValue2->GetExactType(&trElementType));
    }

    ToRelease<ICorDebugValue> trNewArrayValue;
    IfFailRet(ed.pEvalExec->NewArray(ed.pThread, trElementType, cElements, &trNewArrayValue));

    // See DereferenceArrayEvalResult's comment (above EvaluateLinqWhereMethod)
    // for why the func-eval result needs reference-only dereferencing here,
    // not the general DereferenceAndUnboxValue -- unlike EvaluateLinqWhereMethod,
    // which only needs this once outside its loop, Select needs it fresh on
    // every iteration (see this function's own comment above for why).
    for (uint32_t i = 0; i < cElements && Status == S_OK; ++i)
    {
        ToRelease<ICorDebugValue> trDerefReceiverIter;
        BOOL isNullIter = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverIter, &isNullIter)) ||
            isNullIter == TRUE || trDerefReceiverIter == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueIter;
        if (FAILED(Status = trDerefReceiverIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueIter))))
        {
            break;
        }

        ToRelease<ICorDebugValue> trSrcElement;
        if (FAILED(Status = trArrayValueIter->GetElementAtPosition(i, &trSrcElement)))
        {
            break;
        }

        ToRelease<ICorDebugValue> trProjected;
        std::string evalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trSrcElement.GetPtr(), &trProjected, evalOutput);
        if (FAILED(Status))
        {
            output = evalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for element " + std::to_string(i))
                : evalOutput;
            break;
        }

        ToRelease<ICorDebugValue> trDerefNewArrayIter;
        BOOL isNullNewArrayIter = FALSE;
        if (FAILED(Status = DereferenceArrayEvalResult(trNewArrayValue, &trDerefNewArrayIter, &isNullNewArrayIter)) ||
            isNullNewArrayIter == TRUE || trDerefNewArrayIter == nullptr)
        {
            output = "error: failed to access the result array";
            Status = E_UNEXPECTED;
            break;
        }
        // See DereferenceArrayEvalResult's comment above EvaluateLinqWhereMethod:
        // array creation for a non-primitive value-type element type can
        // fail internally in a way that still reports eval success, so
        // this can't be assumed to always succeed just because everything
        // up to here did.
        ToRelease<ICorDebugArrayValue> trNewArrayIter;
        if (FAILED(Status = trDerefNewArrayIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trNewArrayIter))))
        {
            output = "error: 'Select' with a lambda argument could not create the result array for "
                     "this element type (this can happen for non-primitive value types)";
            Status = E_NOTIMPL;
            break;
        }

        ToRelease<ICorDebugValue> trDstElement;
        if (FAILED(Status = trNewArrayIter->GetElementAtPosition(i, &trDstElement)))
        {
            break;
        }

        CorElementType elemTypeSrc = ELEMENT_TYPE_MAX;
        IfFailRet(trProjected->GetType(&elemTypeSrc));
        CorElementType elemTypeDst = ELEMENT_TYPE_MAX;
        IfFailRet(trDstElement->GetType(&elemTypeDst));

        if (FAILED(Status = CopyValue(trProjected, trDstElement, elemTypeSrc, elemTypeDst)))
        {
            output = "error: projected element " + std::to_string(i) +
                     " has a different type than element 0 -- Select requires every element to "
                     "project to the same type";
            break;
        }
    }

    ed.pForcedThisValue = savedForcedThisValue;
    IfFailRet(Status);

    resultEntry.trValue = trNewArrayValue.Detach();
    return S_OK;
}

// SelectMany, alongside EvaluateLinqSelectMethod above. Like Select, the
// lambda body is evaluated once per source element -- but instead of each
// evaluation contributing one destination element, each evaluation must
// itself produce an array (a sub-sequence), and the destination is the
// flattened concatenation of all of them. Only supports a lambda body
// that evaluates to something exposing ICorDebugArrayValue, consistent
// with Where/Select only supporting array receivers, not general
// IEnumerable.
//
// Unlike Select, the total destination length isn't known until every
// sub-sequence has been evaluated, so the "probe one element, then create
// the array" trick doesn't directly apply -- this needs two full passes
// over the source elements instead, both of them real func-eval passes
// (unlike Where's index-only first pass, which doesn't need to
// re-evaluate anything in its second pass). Pass 1 evaluates the lambda
// body for every source element purely to sum up each sub-sequence's
// length, and -- from the first source element only -- read the
// sub-sequence array's own element type the same way Where reads it from
// its receiver. The sub-sequence values themselves are discarded once
// their count/type is read, for the same reason Select's probe discards
// its result: they'd be neutered by the next iteration's func-eval
// anyway, and by the NewArray call below regardless. Pass 2, after the
// destination array is created from the summed length, re-evaluates the
// lambda body for every source element *again* and copies each
// sub-sequence's elements into successive destination slots.
HRESULT EvaluateLinqSelectManyMethod(const std::string &lambdaBody, ICorDebugValue *pReceiver,
                                     EvalStackEntry &resultEntry, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trDerefReceiver;
    BOOL isNull = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiver, &isNull));
    if (isNull == TRUE || trDerefReceiver == nullptr)
    {
        output = "error: Object reference not set to an instance of an object";
        return E_INVALIDARG;
    }

    ToRelease<ICorDebugArrayValue> trArrayValue;
    if (FAILED(trDerefReceiver->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValue))))
    {
        output = "error: 'SelectMany' with a lambda argument is only supported on arrays";
        return E_NOTIMPL;
    }

    uint32_t cElements = 0;
    IfFailRet(trArrayValue->GetCount(&cElements));
    if (cElements > kMaxLambdaMethodElements)
    {
        output = "error: 'SelectMany' with a lambda argument supports at most " +
                 std::to_string(kMaxLambdaMethodElements) + " source elements (collection has " +
                 std::to_string(cElements) + "); each element costs a real func-eval and a timed-out "
                 "eval can corrupt the debug session";
        return E_NOTIMPL;
    }
    if (cElements == 0)
    {
        output = "error: 'SelectMany' with a lambda argument on an empty sequence is not supported "
                 "(cannot determine the result element type without at least one sub-sequence)";
        return E_NOTIMPL;
    }

    ICorDebugValue *const savedForcedThisValue = ed.pForcedThisValue;

    ToRelease<ICorDebugType> trElementType;
    std::vector<uint32_t> subCounts;
    subCounts.reserve(cElements);
    uint64_t totalCount = 0;

    // Pass 1: sum sub-sequence lengths and (from the first one) read the
    // destination element type -- see the function comment above.
    for (uint32_t i = 0; i < cElements && Status == S_OK; ++i)
    {
        ToRelease<ICorDebugValue> trDerefReceiverIter;
        BOOL isNullIter = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverIter, &isNullIter)) ||
            isNullIter == TRUE || trDerefReceiverIter == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueIter;
        if (FAILED(Status = trDerefReceiverIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueIter))))
        {
            break;
        }

        ToRelease<ICorDebugValue> trSrcElement;
        if (FAILED(Status = trArrayValueIter->GetElementAtPosition(i, &trSrcElement)))
        {
            break;
        }

        ToRelease<ICorDebugValue> trSubSeq;
        std::string evalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trSrcElement.GetPtr(), &trSubSeq, evalOutput);
        if (FAILED(Status))
        {
            output = evalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for element " + std::to_string(i))
                : evalOutput;
            break;
        }

        ToRelease<ICorDebugValue> trDerefSubSeq;
        BOOL isNullSubSeq = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(trSubSeq, &trDerefSubSeq, &isNullSubSeq)) ||
            isNullSubSeq == TRUE || trDerefSubSeq == nullptr)
        {
            output = "error: 'SelectMany' lambda body returned null for element " + std::to_string(i);
            Status = E_INVALIDARG;
            break;
        }
        ToRelease<ICorDebugArrayValue> trSubSeqArray;
        if (FAILED(Status = trDerefSubSeq->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trSubSeqArray))))
        {
            output = "error: 'SelectMany' with a lambda argument requires the lambda body to return an array";
            Status = E_NOTIMPL;
            break;
        }

        uint32_t subCount = 0;
        if (FAILED(Status = trSubSeqArray->GetCount(&subCount)))
        {
            break;
        }
        subCounts.push_back(subCount);
        totalCount += subCount;

        if (trElementType == nullptr)
        {
            ToRelease<ICorDebugValue2> trSubSeqValue2;
            if (FAILED(Status = trSubSeqArray->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trSubSeqValue2))))
            {
                break;
            }
            ToRelease<ICorDebugType> trSubSeqType;
            if (FAILED(Status = trSubSeqValue2->GetExactType(&trSubSeqType)))
            {
                break;
            }
            if (FAILED(Status = trSubSeqType->GetFirstTypeParameter(&trElementType)))
            {
                break;
            }
        }
    }

    ed.pForcedThisValue = savedForcedThisValue;
    IfFailRet(Status);

    if (totalCount > kMaxLambdaMethodElements)
    {
        output = "error: 'SelectMany' with a lambda argument supports at most " +
                 std::to_string(kMaxLambdaMethodElements) + " total flattened elements (this would "
                 "produce " + std::to_string(totalCount) + "); each element costs a real func-eval "
                 "and a timed-out eval can corrupt the debug session";
        return E_NOTIMPL;
    }

#ifdef BIT64
    assert(totalCount <= static_cast<uint64_t>(std::numeric_limits<uint32_t>::max()));
#endif
    ToRelease<ICorDebugValue> trNewArrayValue;
    IfFailRet(ed.pEvalExec->NewArray(ed.pThread, trElementType, static_cast<uint32_t>(totalCount), &trNewArrayValue));

    // Pass 2: re-evaluate every source element's sub-sequence again (see
    // the function comment above for why) and copy its elements into
    // successive destination slots.
    ed.pForcedThisValue = savedForcedThisValue;
    uint32_t destIndex = 0;
    for (uint32_t i = 0; i < cElements && Status == S_OK; ++i)
    {
        ToRelease<ICorDebugValue> trDerefReceiverIter;
        BOOL isNullIter = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverIter, &isNullIter)) ||
            isNullIter == TRUE || trDerefReceiverIter == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueIter;
        if (FAILED(Status = trDerefReceiverIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueIter))))
        {
            break;
        }

        ToRelease<ICorDebugValue> trSrcElement;
        if (FAILED(Status = trArrayValueIter->GetElementAtPosition(i, &trSrcElement)))
        {
            break;
        }

        ToRelease<ICorDebugValue> trSubSeq;
        std::string evalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trSrcElement.GetPtr(), &trSubSeq, evalOutput);
        if (FAILED(Status))
        {
            output = evalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for element " + std::to_string(i))
                : evalOutput;
            break;
        }

        ToRelease<ICorDebugValue> trDerefSubSeq;
        BOOL isNullSubSeq = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(trSubSeq, &trDerefSubSeq, &isNullSubSeq)) ||
            isNullSubSeq == TRUE || trDerefSubSeq == nullptr)
        {
            output = "error: 'SelectMany' lambda body returned null for element " + std::to_string(i);
            Status = E_INVALIDARG;
            break;
        }
        ToRelease<ICorDebugArrayValue> trSubSeqArray;
        if (FAILED(Status = trDerefSubSeq->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trSubSeqArray))))
        {
            output = "error: 'SelectMany' with a lambda argument requires the lambda body to return an array";
            Status = E_NOTIMPL;
            break;
        }

        // See DereferenceArrayEvalResult's comment above EvaluateLinqWhereMethod
        // for why this needs the narrower, reference-only dereference (not
        // DereferenceAndUnboxValue), and why array creation for a
        // non-primitive value-type element type can fail even though
        // everything up to here succeeded.
        ToRelease<ICorDebugValue> trDerefNewArrayIter;
        BOOL isNullNewArrayIter = FALSE;
        if (FAILED(Status = DereferenceArrayEvalResult(trNewArrayValue, &trDerefNewArrayIter, &isNullNewArrayIter)) ||
            isNullNewArrayIter == TRUE || trDerefNewArrayIter == nullptr)
        {
            output = "error: failed to access the result array";
            Status = E_UNEXPECTED;
            break;
        }
        ToRelease<ICorDebugArrayValue> trNewArrayIter;
        if (FAILED(Status = trDerefNewArrayIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trNewArrayIter))))
        {
            output = "error: 'SelectMany' with a lambda argument could not create the result array "
                     "for this element type (this can happen for non-primitive value types)";
            Status = E_NOTIMPL;
            break;
        }

        const uint32_t subCount = subCounts.at(i);
        for (uint32_t j = 0; j < subCount && Status == S_OK; ++j)
        {
            ToRelease<ICorDebugValue> trSubElement;
            if (FAILED(Status = trSubSeqArray->GetElementAtPosition(j, &trSubElement)))
            {
                break;
            }

            ToRelease<ICorDebugValue> trDstElement;
            if (FAILED(Status = trNewArrayIter->GetElementAtPosition(destIndex, &trDstElement)))
            {
                break;
            }

            CorElementType elemTypeSrc = ELEMENT_TYPE_MAX;
            IfFailRet(trSubElement->GetType(&elemTypeSrc));
            CorElementType elemTypeDst = ELEMENT_TYPE_MAX;
            IfFailRet(trDstElement->GetType(&elemTypeDst));

            if (FAILED(Status = CopyValue(trSubElement, trDstElement, elemTypeSrc, elemTypeDst)))
            {
                output = "error: element " + std::to_string(destIndex) +
                         " has a different type than the first sub-sequence's elements -- SelectMany "
                         "requires every sub-sequence to contain the same element type";
                break;
            }

            ++destIndex;
        }
    }

    ed.pForcedThisValue = savedForcedThisValue;
    IfFailRet(Status);

    resultEntry.trValue = trNewArrayValue.Detach();
    return S_OK;
}

// A key extracted from evaluating an OrderBy key selector, converted to a
// plain C++ value immediately rather than held as an ICorDebugValue --
// see EvaluateLinqOrderByMethod's comment below for why.
struct OrderByKey
{
    CorElementType elemType = ELEMENT_TYPE_MAX;
    int64_t intValue = 0;
    double doubleValue = 0.0;
    std::string strValue;
};

bool IsSupportedOrderByKeyType(CorElementType elemType)
{
    switch (elemType)
    {
        case ELEMENT_TYPE_BOOLEAN:
        case ELEMENT_TYPE_CHAR:
        case ELEMENT_TYPE_I1:
        case ELEMENT_TYPE_U1:
        case ELEMENT_TYPE_I2:
        case ELEMENT_TYPE_U2:
        case ELEMENT_TYPE_I4:
        case ELEMENT_TYPE_U4:
        case ELEMENT_TYPE_I8:
        case ELEMENT_TYPE_U8:
        case ELEMENT_TYPE_R4:
        case ELEMENT_TYPE_R8:
        case ELEMENT_TYPE_STRING:
            return true;
        default:
            return false;
    }
}

// Extracts a sort key from an already-evaluated key-selector result into a
// plain C++ value immediately, before it risks being neutered by the next
// element's key-selector func-eval, rather than holding onto every
// element's key as an ICorDebugValue across the whole sort. Deliberately
// limited to primitive numeric/bool/char and string key types: comparing
// two arbitrary .NET values generically would need calling their own
// CompareTo/operator< via func-eval, once per comparison the sort makes
// (O(n log n) of them, not O(n) like every other per-element cost in this
// file), which is both slower and considerably riskier than what this
// does instead -- extract once per element, then sort entirely in C++
// with no further func-evals at all.
HRESULT ExtractOrderByKey(const std::string &callerMethodName, ICorDebugValue *pValue, OrderByKey &key, std::string &output)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trDeref;
    BOOL isNull = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pValue, &trDeref, &isNull));
    if (isNull == TRUE || trDeref == nullptr)
    {
        output = "error: '" + callerMethodName + "' key selector returned null";
        return E_INVALIDARG;
    }

    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(trDeref->GetType(&elemType));

    if (!IsSupportedOrderByKeyType(elemType))
    {
        output = "error: '" + callerMethodName + "' only supports a numeric, bool, char, or string key selector result";
        return E_NOTIMPL;
    }

    key.elemType = elemType;

    if (elemType == ELEMENT_TYPE_STRING)
    {
        return PrintStringValue(trDeref, key.strValue);
    }

    ToRelease<ICorDebugGenericValue> trGenValue;
    IfFailRet(trDeref->QueryInterface(IID_ICorDebugGenericValue, reinterpret_cast<void **>(&trGenValue)));

    if (elemType == ELEMENT_TYPE_R4)
    {
        float v = 0.0F;
        IfFailRet(trGenValue->GetValue(static_cast<void *>(&v)));
        key.doubleValue = static_cast<double>(v);
        return S_OK;
    }
    if (elemType == ELEMENT_TYPE_R8)
    {
        double v = 0.0;
        IfFailRet(trGenValue->GetValue(static_cast<void *>(&v)));
        key.doubleValue = v;
        return S_OK;
    }

    // Remaining supported types are all integer-like and fit within 8
    // bytes. ICorDebugGenericValue::GetValue writes exactly the type's
    // own size in bytes starting at the buffer's first byte; zero-
    // initializing the full 8-byte buffer first and then narrowing
    // (before widening back to int64_t) means the correct value comes
    // out regardless of how many bytes were actually written -- the
    // narrow-then-widen cast sequence below does C++'s normal sign
    // extension itself and never looks at whatever's left in the unused
    // upper bytes.
    uint64_t raw = 0;
    IfFailRet(trGenValue->GetValue(static_cast<void *>(&raw)));

    switch (elemType)
    {
        case ELEMENT_TYPE_BOOLEAN: key.intValue = static_cast<int64_t>(static_cast<uint8_t>(raw) != 0); break;
        case ELEMENT_TYPE_CHAR:    key.intValue = static_cast<int64_t>(static_cast<uint16_t>(raw)); break;
        case ELEMENT_TYPE_I1:      key.intValue = static_cast<int64_t>(static_cast<int8_t>(static_cast<uint8_t>(raw))); break; // NOLINT(bugprone-signed-char-misuse,cert-str34-c)
        case ELEMENT_TYPE_U1:      key.intValue = static_cast<int64_t>(static_cast<uint8_t>(raw)); break;
        case ELEMENT_TYPE_I2:      key.intValue = static_cast<int64_t>(static_cast<int16_t>(raw)); break;
        case ELEMENT_TYPE_U2:      key.intValue = static_cast<int64_t>(static_cast<uint16_t>(raw)); break;
        case ELEMENT_TYPE_I4:      key.intValue = static_cast<int64_t>(static_cast<int32_t>(raw)); break;
        case ELEMENT_TYPE_U4:      key.intValue = static_cast<int64_t>(static_cast<uint32_t>(raw)); break;
        case ELEMENT_TYPE_I8:
        case ELEMENT_TYPE_U8:
            // U8 values above INT64_MAX compare incorrectly against
            // smaller ones (wraps negative) -- an accepted limitation
            // for sort-key purposes rather than a separate unsigned
            // comparison path.
            key.intValue = static_cast<int64_t>(raw);
            break;
        default:
            return E_UNEXPECTED; // unreachable -- IsSupportedOrderByKeyType already filtered this
    }
    return S_OK;
}

// Used by EvaluateLinqGroupByMethod below to bucket elements -- same
// key-type restriction as ExtractOrderByKey (both call sites for the same
// underlying reason: comparing two arbitrary .NET values generically
// needs Equals()/CompareTo() via func-eval).
bool OrderByKeysEqual(const OrderByKey &lhs, const OrderByKey &rhs)
{
    if (lhs.elemType != rhs.elemType)
    {
        return false;
    }
    if (lhs.elemType == ELEMENT_TYPE_STRING)
    {
        return lhs.strValue == rhs.strValue;
    }
    if (lhs.elemType == ELEMENT_TYPE_R4 || lhs.elemType == ELEMENT_TYPE_R8)
    {
        return lhs.doubleValue == rhs.doubleValue;
    }
    return lhs.intValue == rhs.intValue;
}

// OrderBy, alongside EvaluateLinqWhereMethod above. Filters nothing --
// the destination has the same length and the same element type as the
// source (reusing Where's own "read the element type from the receiver's
// own array type" approach, not a projected type like Select) -- but
// reorders elements by a key computed once per element via the lambda
// body. See ExtractOrderByKey above for why the keys themselves are
// converted to plain C++ values immediately rather than held as
// ICorDebugValues the way Where holds matched indices, and why key
// selector results are limited to primitive/string types.
//
// A stable sort (std::stable_sort) matches C#'s own documented guarantee
// for OrderBy: elements with equal keys keep their original relative
// order.
HRESULT EvaluateLinqOrderByMethod(const std::string &lambdaBody, ICorDebugValue *pReceiver,
                                  EvalStackEntry &resultEntry, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trDerefReceiver;
    BOOL isNull = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiver, &isNull));
    if (isNull == TRUE || trDerefReceiver == nullptr)
    {
        output = "error: Object reference not set to an instance of an object";
        return E_INVALIDARG;
    }

    ToRelease<ICorDebugArrayValue> trArrayValue;
    if (FAILED(trDerefReceiver->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValue))))
    {
        output = "error: 'OrderBy' with a lambda argument is only supported on arrays";
        return E_NOTIMPL;
    }

    uint32_t cElements = 0;
    IfFailRet(trArrayValue->GetCount(&cElements));
    if (cElements > kMaxLambdaMethodElements)
    {
        output = "error: 'OrderBy' with a lambda argument supports at most " +
                 std::to_string(kMaxLambdaMethodElements) + " elements (collection has " +
                 std::to_string(cElements) + "); each element costs a real func-eval and a timed-out "
                 "eval can corrupt the debug session";
        return E_NOTIMPL;
    }

    // Destination element type: same as the source's own element type,
    // read once up front the same way EvaluateLinqWhereMethod does --
    // OrderBy reorders, it doesn't project.
    ToRelease<ICorDebugValue2> trReceiverValue2;
    IfFailRet(trArrayValue->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trReceiverValue2)));
    ToRelease<ICorDebugType> trArrayType;
    IfFailRet(trReceiverValue2->GetExactType(&trArrayType));
    ToRelease<ICorDebugType> trElementType;
    IfFailRet(trArrayType->GetFirstTypeParameter(&trElementType));

    std::vector<std::pair<uint32_t, OrderByKey>> keyed;
    keyed.reserve(cElements);

    ICorDebugValue *const savedForcedThisValue = ed.pForcedThisValue;

    for (uint32_t i = 0; i < cElements && Status == S_OK; ++i)
    {
        ToRelease<ICorDebugValue> trDerefReceiverIter;
        BOOL isNullIter = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverIter, &isNullIter)) ||
            isNullIter == TRUE || trDerefReceiverIter == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueIter;
        if (FAILED(Status = trDerefReceiverIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueIter))))
        {
            break;
        }

        ToRelease<ICorDebugValue> trElement;
        if (FAILED(Status = trArrayValueIter->GetElementAtPosition(i, &trElement)))
        {
            break;
        }

        ToRelease<ICorDebugValue> trKeyResult;
        std::string evalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trElement.GetPtr(), &trKeyResult, evalOutput);
        if (FAILED(Status))
        {
            output = evalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for element " + std::to_string(i))
                : evalOutput;
            break;
        }

        OrderByKey key;
        std::string keyOutput;
        Status = ExtractOrderByKey("OrderBy", trKeyResult, key, keyOutput);
        if (FAILED(Status))
        {
            output = keyOutput;
            break;
        }

        if (!keyed.empty() && key.elemType != keyed.front().second.elemType)
        {
            output = "error: 'OrderBy' key selector must return the same type for every element";
            Status = E_INVALIDARG;
            break;
        }

        keyed.emplace_back(i, std::move(key));
    }

    ed.pForcedThisValue = savedForcedThisValue;
    IfFailRet(Status);

    std::stable_sort(keyed.begin(), keyed.end(),
                     [](const std::pair<uint32_t, OrderByKey> &a, const std::pair<uint32_t, OrderByKey> &b)
                     {
                         const OrderByKey &ka = a.second;
                         const OrderByKey &kb = b.second;
                         if (ka.elemType == ELEMENT_TYPE_STRING)
                         {
                             return ka.strValue < kb.strValue;
                         }
                         if (ka.elemType == ELEMENT_TYPE_R4 || ka.elemType == ELEMENT_TYPE_R8)
                         {
                             return ka.doubleValue < kb.doubleValue;
                         }
                         return ka.intValue < kb.intValue;
                     });

    ToRelease<ICorDebugValue> trNewArrayValue;
    IfFailRet(ed.pEvalExec->NewArray(ed.pThread, trElementType, cElements, &trNewArrayValue));

    // See DereferenceArrayEvalResult's comment above EvaluateLinqWhereMethod
    // for why this needs the narrower, reference-only dereference, and why
    // array creation for a non-primitive value-type element type can fail
    // even though everything up to here succeeded. Safe to do only once
    // here (like EvaluateLinqWhereMethod, not per-iteration like
    // EvaluateLinqSelectMethod): nothing between this point and the end of
    // the copy loop below is a func-eval.
    ToRelease<ICorDebugValue> trDerefNewArrayValue;
    BOOL isNullNewArray = FALSE;
    IfFailRet(DereferenceArrayEvalResult(trNewArrayValue, &trDerefNewArrayValue, &isNullNewArray));
    if (isNullNewArray == TRUE || trDerefNewArrayValue == nullptr)
    {
        output = "error: failed to create the result array";
        return E_UNEXPECTED;
    }
    ToRelease<ICorDebugArrayValue> trNewArray;
    if (FAILED(trDerefNewArrayValue->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trNewArray))))
    {
        output = "error: 'OrderBy' with a lambda argument could not create the result array for this "
                 "element type (this can happen for non-primitive value types)";
        return E_NOTIMPL;
    }

    ToRelease<ICorDebugValue> trDerefReceiverCopy;
    BOOL isNullCopy = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiverCopy, &isNullCopy));
    if (isNullCopy == TRUE || trDerefReceiverCopy == nullptr)
    {
        output = "error: Object reference not set to an instance of an object";
        return E_INVALIDARG;
    }
    ToRelease<ICorDebugArrayValue> trArrayValueCopy;
    IfFailRet(trDerefReceiverCopy->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueCopy)));

    for (uint32_t j = 0; j < cElements; ++j)
    {
        const uint32_t srcIndex = keyed.at(j).first;

        ToRelease<ICorDebugValue> trSrcElement;
        IfFailRet(trArrayValueCopy->GetElementAtPosition(srcIndex, &trSrcElement));

        ToRelease<ICorDebugValue> trDstElement;
        IfFailRet(trNewArray->GetElementAtPosition(j, &trDstElement));

        CorElementType elemTypeSrc = ELEMENT_TYPE_MAX;
        IfFailRet(trSrcElement->GetType(&elemTypeSrc));
        CorElementType elemTypeDst = ELEMENT_TYPE_MAX;
        IfFailRet(trDstElement->GetType(&elemTypeDst));

        IfFailRet(CopyValue(trSrcElement, trDstElement, elemTypeSrc, elemTypeDst));
    }

    resultEntry.trValue = trNewArrayValue.Detach();
    return S_OK;
}

struct GroupByGroup
{
    OrderByKey key;
    std::vector<uint32_t> indices;
};

// GroupBy, alongside the other Linq* functions above. Real C# GroupBy
// returns IEnumerable<IGrouping<TKey, TSource>> -- IGrouping's actual
// runtime type (System.Linq.Lookup<,>.Grouping) is an internal
// implementation detail with no public constructor, not something that
// can safely be constructed by hand via func-eval without depending on
// CoreCLR-version-specific internal layout. Materializes a real, always-
// constructible BCL type instead: System.Tuple<TKey, TSource[]>[], one
// entry per distinct key -- .Item1 holds the group key, .Item2 holds the
// group's matched elements as a real array, both readable in the
// debugger exactly like any other object/array result.
//
// Specifically System.Tuple (a class), not the newer, more idiomatic
// System.ValueTuple or System.Collections.Generic.KeyValuePair (both
// structs) -- confirmed live that either one fails to array-ify with the
// exact same struct-array-creation CoreCLR/mscordbi limitation the
// comment above DereferenceArrayEvalResult documents (a non-primitive
// value-type array element throws ArgumentOutOfRangeException inside
// NewParameterizedArray, unconditionally, regardless of whether the type
// itself is otherwise perfectly constructible). Tuple sidesteps this
// entirely by being a reference type.
//
// Like OrderBy, needs an equality comparison rather than full ordering,
// but the same underlying problem applies -- comparing two arbitrary
// .NET values generically needs Equals() via func-eval, once per
// (element, existing-group) check -- so key selector results are
// restricted the same way OrderBy's are, reusing OrderByKey/
// ExtractOrderByKey/OrderByKeysEqual directly. Pass 1 computes and
// buckets keys; groups are emitted in first-occurrence order and each
// group's own elements stay in source order, matching LINQ's documented
// GroupBy guarantee, since buckets are only ever appended to in a single
// source-order pass, never reordered.
//
// Once bucketed, two throwaway probes (same "materialize/evaluate once,
// discard, do the real work uniformly afterward" trick Select's own
// probe uses) discover the two live ICorDebugTypes needed to build
// Tuple<TKey, TSource[]>'s parameterized ICorDebugType and find its
// constructor: a zero-length TSource[] for the array type, and one extra
// key-selector evaluation for the key type. There's no user-typed
// "Tuple<...>" source text here for GetFrontStackEntryType-style
// resolution to parse generic arguments out of (unlike
// ObjectCreationExpression), so the unparameterized type is found by its
// plain metadata name and instantiated directly via
// ICorDebugClass2::GetParameterizedType, the same API
// metadata/helpers.cpp's file-local CreateParameterizedType (used by the
// unrelated DebuggerTypeProxy machinery) calls internally.
//
// The main fill loop then reprocesses every group for real: builds its
// TSource[] array, re-evaluates the key selector against the group's
// first element for a live key value, calls the constructor, and copies
// the constructed Tuple into the destination -- re-dereferencing the
// destination array fresh each iteration (like EvaluateLinqSelectMany
// Method's loop, not EvaluateLinqWhereMethod's single dereference) since
// each iteration's own array-build/key-eval/constructor-call func-evals
// can neuter a previous iteration's dereferenced handle.
HRESULT EvaluateLinqGroupByMethod(const std::string &lambdaBody, ICorDebugValue *pReceiver,
                                  EvalStackEntry &resultEntry, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trDerefReceiver;
    BOOL isNull = FALSE;
    IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiver, &isNull));
    if (isNull == TRUE || trDerefReceiver == nullptr)
    {
        output = "error: Object reference not set to an instance of an object";
        return E_INVALIDARG;
    }

    ToRelease<ICorDebugArrayValue> trArrayValue;
    if (FAILED(trDerefReceiver->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValue))))
    {
        output = "error: 'GroupBy' with a lambda argument is only supported on arrays";
        return E_NOTIMPL;
    }

    uint32_t cElements = 0;
    IfFailRet(trArrayValue->GetCount(&cElements));
    if (cElements > kMaxLambdaMethodElements)
    {
        output = "error: 'GroupBy' with a lambda argument supports at most " +
                 std::to_string(kMaxLambdaMethodElements) + " elements (collection has " +
                 std::to_string(cElements) + "); each element costs a real func-eval and a timed-out "
                 "eval can corrupt the debug session";
        return E_NOTIMPL;
    }
    if (cElements == 0)
    {
        output = "error: 'GroupBy' with a lambda argument on an empty sequence is not supported "
                 "(cannot determine the result element type without at least one element)";
        return E_NOTIMPL;
    }

    // Source element type, for each group's own TSource[] array -- same
    // as EvaluateLinqWhereMethod reads it from the receiver's own type.
    ToRelease<ICorDebugValue2> trReceiverValue2;
    IfFailRet(trArrayValue->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trReceiverValue2)));
    ToRelease<ICorDebugType> trArrayType;
    IfFailRet(trReceiverValue2->GetExactType(&trArrayType));
    ToRelease<ICorDebugType> trSourceElementType;
    IfFailRet(trArrayType->GetFirstTypeParameter(&trSourceElementType));

    std::vector<GroupByGroup> groups;

    ICorDebugValue *const savedForcedThisValue = ed.pForcedThisValue;

    // Pass 1: compute and bucket keys -- see the function comment above.
    for (uint32_t i = 0; i < cElements && Status == S_OK; ++i)
    {
        ToRelease<ICorDebugValue> trDerefReceiverIter;
        BOOL isNullIter = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverIter, &isNullIter)) ||
            isNullIter == TRUE || trDerefReceiverIter == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueIter;
        if (FAILED(Status = trDerefReceiverIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueIter))))
        {
            break;
        }

        ToRelease<ICorDebugValue> trElement;
        if (FAILED(Status = trArrayValueIter->GetElementAtPosition(i, &trElement)))
        {
            break;
        }

        ToRelease<ICorDebugValue> trKeyResult;
        std::string evalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trElement.GetPtr(), &trKeyResult, evalOutput);
        if (FAILED(Status))
        {
            output = evalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for element " + std::to_string(i))
                : evalOutput;
            break;
        }

        OrderByKey key;
        std::string keyOutput;
        Status = ExtractOrderByKey("GroupBy", trKeyResult, key, keyOutput);
        if (FAILED(Status))
        {
            output = keyOutput;
            break;
        }

        if (!groups.empty() && key.elemType != groups.front().key.elemType)
        {
            output = "error: 'GroupBy' key selector must return the same type for every element";
            Status = E_INVALIDARG;
            break;
        }

        auto existingGroup = std::find_if(groups.begin(), groups.end(),
            [&key](const GroupByGroup &g) { return OrderByKeysEqual(g.key, key); });
        if (existingGroup == groups.end())
        {
            groups.push_back(GroupByGroup{std::move(key), std::vector<uint32_t>{i}});
        }
        else
        {
            existingGroup->indices.push_back(i);
        }
    }

    ed.pForcedThisValue = savedForcedThisValue;
    IfFailRet(Status);

    // Probe 1: a throwaway zero-length TSource[] purely to read back its
    // own exact type (Select's probe trick) -- avoids entangling this
    // type discovery with building any *real* group's array below.
    ToRelease<ICorDebugValue> trProbeArrayValue;
    IfFailRet(ed.pEvalExec->NewArray(ed.pThread, trSourceElementType, 0, &trProbeArrayValue));
    ToRelease<ICorDebugValue> trDerefProbeArray;
    BOOL isNullProbeArray = FALSE;
    IfFailRet(DereferenceArrayEvalResult(trProbeArrayValue, &trDerefProbeArray, &isNullProbeArray));
    if (isNullProbeArray == TRUE || trDerefProbeArray == nullptr)
    {
        output = "error: failed to create the result array";
        return E_UNEXPECTED;
    }
    ToRelease<ICorDebugValue2> trProbeArrayValue2;
    IfFailRet(trDerefProbeArray->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trProbeArrayValue2)));
    ToRelease<ICorDebugType> trGroupArrayType;
    IfFailRet(trProbeArrayValue2->GetExactType(&trGroupArrayType));

    // Probe 2: re-evaluate the key selector against the first group's
    // first element purely to read the key's own exact type; the value
    // itself is discarded the same way Select's probe result is -- it
    // will be neutered by the constructor calls below regardless, and is
    // re-computed for real (per group) in the fill loop.
    ToRelease<ICorDebugType> trKeyType;
    {
        ToRelease<ICorDebugValue> trDerefReceiverProbe;
        BOOL isNullProbe = FALSE;
        IfFailRet(DereferenceAndUnboxValue(pReceiver, &trDerefReceiverProbe, &isNullProbe));
        if (isNullProbe == TRUE || trDerefReceiverProbe == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            return E_INVALIDARG;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueProbe;
        IfFailRet(trDerefReceiverProbe->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueProbe)));

        ToRelease<ICorDebugValue> trProbeElement;
        IfFailRet(trArrayValueProbe->GetElementAtPosition(groups.front().indices.front(), &trProbeElement));

        ToRelease<ICorDebugValue> trKeyProbeResult;
        std::string evalOutput;
        IfFailRet(ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                           trProbeElement.GetPtr(), &trKeyProbeResult, evalOutput));
        ed.pForcedThisValue = savedForcedThisValue;

        ToRelease<ICorDebugValue> trDerefKeyProbe;
        BOOL isNullKeyProbe = FALSE;
        IfFailRet(DereferenceAndUnboxValue(trKeyProbeResult, &trDerefKeyProbe, &isNullKeyProbe));
        ToRelease<ICorDebugValue2> trKeyProbeValue2;
        IfFailRet(trDerefKeyProbe->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trKeyProbeValue2)));
        IfFailRet(trKeyProbeValue2->GetExactType(&trKeyType));
    }

    // Resolve System.Tuple<TKey, TSource[]>'s ICorDebugClass by its plain
    // metadata name (no "<...>" to parse -- see the function comment
    // above for why this can't go through GetFrontStackEntryType/
    // MetadataHelpers::FindType's own generic-argument handling), then
    // build the parameterized instantiation directly from the two live
    // types just discovered.
    ToRelease<ICorDebugModule> trTupleModule;
    IfFailRet(MetadataHelpers::FindTypeModule({"System", "Tuple`2"}, ed.pThread, &trTupleModule));
    ToRelease<IUnknown> trTupleUnknown;
    IfFailRet(trTupleModule->GetMetaDataInterface(IID_IMetaDataImport, &trTupleUnknown));
    ToRelease<IMetaDataImport> trTupleMDImport;
    IfFailRet(trTupleUnknown->QueryInterface(IID_IMetaDataImport, reinterpret_cast<void **>(&trTupleMDImport)));
    mdTypeDef tupleTypeDef = mdTypeDefNil;
    IfFailRet(trTupleMDImport->FindTypeDefByName(to_utf16("System.Tuple`2").c_str(), mdTypeDefNil, &tupleTypeDef));
    ToRelease<ICorDebugClass> trTupleClass;
    IfFailRet(trTupleModule->GetClassFromToken(tupleTypeDef, &trTupleClass));
    ToRelease<ICorDebugClass2> trTupleClass2;
    IfFailRet(trTupleClass->QueryInterface(IID_ICorDebugClass2, reinterpret_cast<void **>(&trTupleClass2)));

    std::array<ICorDebugType *, 2> tupleTypeArgs{trKeyType.GetPtr(), trGroupArrayType.GetPtr()};
    ToRelease<ICorDebugType> trTupleType;
    IfFailRet(trTupleClass2->GetParameterizedType(ELEMENT_TYPE_CLASS, static_cast<uint32_t>(tupleTypeArgs.size()), tupleTypeArgs.data(), &trTupleType));

    // Tuple<T1, T2> has exactly one public 2-arg constructor -- no
    // overload resolution needed, unlike ObjectCreationExpression's
    // general case.
    ToRelease<ICorDebugFunction> trTupleCtor;
    IfFailRet(Evaluator::WalkMethods(trTupleType, false, nullptr,
        [&](bool isStatic, const std::string &methodName, Evaluator::ReturnElementType &,
           std::vector<SigElementType> &methodArgs, const Evaluator::GetFunctionCallback &getFunction) -> HRESULT
        {
            if (isStatic || methodName != ".ctor" || methodArgs.size() != 2)
            {
                return S_OK; // Return with success to continue walk.
            }

            IfFailRet(getFunction(&trTupleCtor));
            return S_CAN_EXIT; // Fast exit from the loop.
        }));

    if (trTupleCtor == nullptr)
    {
        output = "error: 'GroupBy' could not find Tuple's constructor";
        return E_UNEXPECTED;
    }

    // Tuple<,>'s constructor is itself non-generic, but the *type* it's
    // constructed on is generic -- ICorDebugEval2::NewParameterizedObject
    // (via EvalExec::CallConstructor) needs the type's own generic type
    // arguments regardless, the same way ObjectCreationExpression passes
    // them for e.g. `new List<int>()`. Metadata, not a runtime value, so
    // safe to compute once and reuse for every group's constructor call
    // in the fill loop below.
    std::vector<ToRelease<ICorDebugType>> trTupleTypeParams;
    ToRelease<ICorDebugTypeEnum> trTupleTypeEnum;
    if (SUCCEEDED(trTupleType->EnumerateTypeParameters(&trTupleTypeEnum)))
    {
        ICorDebugType *pCurType = nullptr;
        ULONG fetched = 0;
        while (SUCCEEDED(trTupleTypeEnum->Next(1, &pCurType, &fetched)) && fetched == 1)
        {
            trTupleTypeParams.emplace_back(pCurType);
        }
    }

    ToRelease<ICorDebugValue> trNewArrayValue;
    IfFailRet(ed.pEvalExec->NewArray(ed.pThread, trTupleType, static_cast<uint32_t>(groups.size()), &trNewArrayValue));

    // Main fill loop: reprocess every group for real (including the
    // first, whose array/key were only ever probed above, not kept) --
    // see the function comment above for why the destination array needs
    // re-dereferencing fresh every iteration here, unlike
    // EvaluateLinqWhereMethod's single dereference.
    for (size_t g = 0; g < groups.size() && Status == S_OK; ++g)
    {
        const GroupByGroup &group = groups.at(g);
        const auto groupCount = static_cast<uint32_t>(group.indices.size());

        // Build this group's own TSource[] array.
        ToRelease<ICorDebugValue> trGroupArrayValue;
        if (FAILED(Status = ed.pEvalExec->NewArray(ed.pThread, trSourceElementType, groupCount, &trGroupArrayValue)))
        {
            break;
        }
        ToRelease<ICorDebugValue> trDerefGroupArray;
        BOOL isNullGroupArray = FALSE;
        if (FAILED(Status = DereferenceArrayEvalResult(trGroupArrayValue, &trDerefGroupArray, &isNullGroupArray)) ||
            isNullGroupArray == TRUE || trDerefGroupArray == nullptr)
        {
            output = "error: failed to create the result array";
            Status = E_UNEXPECTED;
            break;
        }
        ToRelease<ICorDebugArrayValue> trGroupArray;
        if (FAILED(Status = trDerefGroupArray->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trGroupArray))))
        {
            output = "error: 'GroupBy' with a lambda argument could not create the result array for this "
                     "element type (this can happen for non-primitive value types)";
            Status = E_NOTIMPL;
            break;
        }

        ToRelease<ICorDebugValue> trDerefReceiverFill;
        BOOL isNullFill = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverFill, &isNullFill)) ||
            isNullFill == TRUE || trDerefReceiverFill == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueFill;
        if (FAILED(Status = trDerefReceiverFill->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueFill))))
        {
            break;
        }

        for (uint32_t j = 0; j < groupCount && Status == S_OK; ++j)
        {
            ToRelease<ICorDebugValue> trSrcElement;
            if (FAILED(Status = trArrayValueFill->GetElementAtPosition(group.indices.at(j), &trSrcElement)))
            {
                break;
            }
            ToRelease<ICorDebugValue> trDstElement;
            if (FAILED(Status = trGroupArray->GetElementAtPosition(j, &trDstElement)))
            {
                break;
            }

            CorElementType elemTypeSrc = ELEMENT_TYPE_MAX;
            IfFailRet(trSrcElement->GetType(&elemTypeSrc));
            CorElementType elemTypeDst = ELEMENT_TYPE_MAX;
            IfFailRet(trDstElement->GetType(&elemTypeDst));

            if (FAILED(Status = CopyValue(trSrcElement, trDstElement, elemTypeSrc, elemTypeDst)))
            {
                output = "error: failed to copy element " + std::to_string(j) + " into group " + std::to_string(g);
                break;
            }
        }
        if (FAILED(Status))
        {
            break;
        }

        // Re-evaluate the key selector against this group's first
        // (original) element for a live key value -- see the function
        // comment above.
        ToRelease<ICorDebugValue> trDerefReceiverKey;
        BOOL isNullKey = FALSE;
        if (FAILED(Status = DereferenceAndUnboxValue(pReceiver, &trDerefReceiverKey, &isNullKey)) ||
            isNullKey == TRUE || trDerefReceiverKey == nullptr)
        {
            output = "error: Object reference not set to an instance of an object";
            break;
        }
        ToRelease<ICorDebugArrayValue> trArrayValueKey;
        if (FAILED(Status = trDerefReceiverKey->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trArrayValueKey))))
        {
            break;
        }
        ToRelease<ICorDebugValue> trKeyElement;
        if (FAILED(Status = trArrayValueKey->GetElementAtPosition(group.indices.front(), &trKeyElement)))
        {
            break;
        }
        ToRelease<ICorDebugValue> trKeyValue;
        std::string keyEvalOutput;
        Status = ed.pEvalStackMachine->EvaluateExpression(ed.pThread, ed.frameLevel, lambdaBody, ed.specifier,
                                                          trKeyElement.GetPtr(), &trKeyValue, keyEvalOutput);
        if (FAILED(Status))
        {
            output = keyEvalOutput.empty()
                ? ("error: failed to evaluate lambda body '" + lambdaBody + "' for group " + std::to_string(g))
                : keyEvalOutput;
            break;
        }

        // Build the Tuple<TKey, TSource[]> for this group. The group
        // array's func-eval result (trGroupArrayValue, not the
        // dereferenced trGroupArray) is what a reference-typed
        // constructor argument needs -- matches how every other argument
        // value in this file is passed by its own func-eval result, not
        // a QI'd interface on it.
        std::array<ICorDebugValue *, 2> tupleArgs{trKeyValue.GetPtr(), trGroupArrayValue.GetPtr()};
        ToRelease<ICorDebugValue> trTupleValue;
        if (FAILED(Status = ed.pEvalExec->CallConstructor(ed.pThread, trTupleCtor, trTupleTypeParams,
                                                          tupleArgs.data(), static_cast<uint32_t>(tupleArgs.size()), &trTupleValue)))
        {
            output = "error: failed to construct the group " + std::to_string(g) + " result";
            break;
        }

        // Unlike EvaluateLinqWhereMethod's non-reference element copies,
        // no DereferenceAndUnboxValue here: CopyValue's ELEMENT_TYPE_CLASS
        // branch itself expects a *reference*-shaped source (it QIs for
        // ICorDebugReferenceValue and copies the referenced address), the
        // same shape GetElementAtPosition already returns for every other
        // class-typed copy in this file -- CallConstructor's own result
        // for a class is already reference-shaped, so fully dereferencing
        // it here would strip exactly what CopyValue needs.

        // See DereferenceArrayEvalResult's comment above EvaluateLinqWhereMethod
        // for why this needs the narrower, reference-only dereference: the
        // constructor call above is a func-eval that can neuter the
        // destination array's own previously-dereferenced handle.
        ToRelease<ICorDebugValue> trDerefNewArrayIter;
        BOOL isNullNewArrayIter = FALSE;
        if (FAILED(Status = DereferenceArrayEvalResult(trNewArrayValue, &trDerefNewArrayIter, &isNullNewArrayIter)) ||
            isNullNewArrayIter == TRUE || trDerefNewArrayIter == nullptr)
        {
            output = "error: failed to access the result array";
            Status = E_UNEXPECTED;
            break;
        }
        ToRelease<ICorDebugArrayValue> trNewArrayIter;
        if (FAILED(Status = trDerefNewArrayIter->QueryInterface(IID_ICorDebugArrayValue, reinterpret_cast<void **>(&trNewArrayIter))))
        {
            break;
        }
        ToRelease<ICorDebugValue> trDstGroupElement;
        if (FAILED(Status = trNewArrayIter->GetElementAtPosition(static_cast<uint32_t>(g), &trDstGroupElement)))
        {
            break;
        }

        CorElementType elemTypeSrc = ELEMENT_TYPE_MAX;
        IfFailRet(trTupleValue->GetType(&elemTypeSrc));
        CorElementType elemTypeDst = ELEMENT_TYPE_MAX;
        IfFailRet(trDstGroupElement->GetType(&elemTypeDst));

        if (FAILED(Status = CopyValue(trTupleValue, trDstGroupElement, elemTypeSrc, elemTypeDst)))
        {
            output = "error: failed to store group " + std::to_string(g) + " result";
            break;
        }
    }

    ed.pForcedThisValue = savedForcedThisValue;
    IfFailRet(Status);

    resultEntry.trValue = trNewArrayValue.Detach();
    return S_OK;
}

HRESULT ImplicitCast(ICorDebugValue *pSrcValue, ICorDebugValue *pDstValue, bool srcLiteral, EvalData &ed)
{
    HRESULT Status = S_OK;

    // Value with type was provided by caller, result must be implicitly cast to this type.
    // https://docs.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/conversions#implicit-numeric-conversions
    // https://docs.microsoft.com/en-us/dotnet/csharp/language-reference/builtin-types/integral-numeric-types#integer-literals

    ToRelease<ICorDebugValue> trRealValue1;
    CorElementType elemType1 = ELEMENT_TYPE_MAX;
    IfFailRet(GetRealValueWithType(pSrcValue, &trRealValue1, &elemType1));

    ToRelease<ICorDebugValue> trRealValue2;
    CorElementType elemType2 = ELEMENT_TYPE_MAX;
    IfFailRet(GetRealValueWithType(pDstValue, &trRealValue2, &elemType2));

    bool haveSameType = true;
    if (elemType1 == elemType2)
    {
        if (elemType2 == ELEMENT_TYPE_VALUETYPE || elemType2 == ELEMENT_TYPE_CLASS)
        {
            std::string metadataName1;
            IfFailRet(MetadataHelpers::GetFQMDTypeNameByICorValue(trRealValue1, metadataName1));
            std::string metadataName2;
            IfFailRet(MetadataHelpers::GetFQMDTypeNameByICorValue(trRealValue2, metadataName2));

            if (metadataName1 != metadataName2)
            {
                haveSameType = false;
            }
        }
    }
    else
    {
        haveSameType = false;
    }

    if (!haveSameType && (elemType1 == ELEMENT_TYPE_VALUETYPE || elemType2 == ELEMENT_TYPE_VALUETYPE ||
                          elemType1 == ELEMENT_TYPE_CLASS || elemType2 == ELEMENT_TYPE_CLASS ||
                          elemType1 == ELEMENT_TYPE_STRING || elemType2 == ELEMENT_TYPE_STRING))
    {
        ToRelease<ICorDebugValue> trResultValue;
        if (FAILED(Status = CallCastOperator("op_Implicit", trRealValue1, trRealValue2, trRealValue1, &trResultValue, ed)) &&
            FAILED(Status = CallCastOperator("op_Implicit", trRealValue2, trRealValue2, trRealValue1, &trResultValue, ed)))
        {
            return Status;
        }

        trRealValue1.Free();
        IfFailRet(GetRealValueWithType(trResultValue, &trRealValue1, &elemType1));

        haveSameType = true;
    }

    if (haveSameType)
    {
        return CopyValue(trRealValue1, trRealValue2, elemType1, elemType2);
    }

    if (!PrimitiveTypes::IsPrimitiveType(elemType1) || !PrimitiveTypes::IsPrimitiveType(elemType2))
    {
        return E_INVALIDARG;
    }

    return (srcLiteral && elemType1 == ELEMENT_TYPE_I4) ?
        PrimitiveTypes::ImplicitCastIntLiteral(trRealValue1, trRealValue2) :
        PrimitiveTypes::ImplicitCast(trRealValue1, trRealValue2);
}

HRESULT CallBinaryOperator(const std::string &opName, ICorDebugValue *pValue, ICorDebugValue *pType1Value,
                           ICorDebugValue *pType2Value, ICorDebugValue **pResultValue, EvalData &ed)
{
    HRESULT Status = S_OK;
    std::string typeName1;
    CorElementType elemType1 = ELEMENT_TYPE_MAX;
    IfFailRet(GetArgData(pType1Value, typeName1, elemType1));
    std::string typeName2;
    CorElementType elemType2 = ELEMENT_TYPE_MAX;
    IfFailRet(GetArgData(pType2Value, typeName2, elemType2));
    // https://docs.microsoft.com/en-us/dotnet/csharp/language-reference/operators/operator-overloading
    // A unary operator has one input parameter. A binary operator has two input parameters. In each case,
    // at least one parameter must have type T or T? where T is the type that contains the operator declaration.
    std::string typeName;
    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(GetArgData(pValue, typeName, elemType));
    if ((elemType != elemType1 || typeName != typeName1) && (elemType != elemType2 || typeName != typeName2))
    {
        return E_INVALIDARG;
    }

    ToRelease<ICorDebugValue> trTypeValue;
    auto CallOperator =
        [&](std::function<HRESULT(std::vector<SigElementType> &)> cb) -> HRESULT
        {
            ToRelease<ICorDebugFunction> trFunc;
            IfFailRet(Evaluator::WalkMethods(pValue, true,
                [&](bool isStatic, const std::string &methodName, Evaluator::ReturnElementType &,
                    std::vector<SigElementType> &methodArgs, const Evaluator::GetFunctionCallback &getFunction) -> HRESULT
                {
                    if (!isStatic || methodArgs.size() != 2 || opName != methodName || FAILED(cb(methodArgs)))
                    {
                        return S_OK; // Return with success to continue walk.
                    }

                    IfFailRet(getFunction(&trFunc));

                    return S_CAN_EXIT; // Fast exit from loop, since we already found trFunc.
                }));

            if (trFunc == nullptr)
            {
                return E_INVALIDARG;
            }

            std::array<ICorDebugValue *, 2> argsValue{pType1Value, pType2Value};
            return ed.pEvalExec->CallFunction(ed.pThread, trFunc, nullptr, nullptr, argsValue.data(),
                                              2, ed.specifier, pResultValue);
        };

    // Try to execute operator for exact same type as provided values.
    if (SUCCEEDED(CallOperator([&](std::vector<SigElementType> &methodArgs) {
            return elemType1 != methodArgs.at(0).elemType || typeName1 != methodArgs.at(0).metadataTypeName ||
                    elemType2 != methodArgs.at(1).elemType || typeName2 != methodArgs.at(1).metadataTypeName
                    ? E_FAIL : S_OK;
        })))
    {
        return S_OK;
    }

    // Try to execute operator with implicit cast for second value.
    // Make sure we don't cast "base" struct/class value for this case,
    // since "... at least one parameter must have type T...".
    if (elemType == elemType1 && typeName == typeName1 &&
        SUCCEEDED(CallOperator([&](std::vector<SigElementType> &methodArgs) {
            if (elemType1 != methodArgs.at(0).elemType || typeName1 != methodArgs.at(0).metadataTypeName)
            {
                return E_FAIL;
            }

            ToRelease<ICorDebugValue> trResultValue;
            if (FAILED(CallCastOperator("op_Implicit", pType1Value, methodArgs.at(1).elemType, methodArgs.at(1).metadataTypeName,
                                        pType2Value, &trResultValue, ed)) &&
                FAILED(CallCastOperator("op_Implicit", pType2Value, methodArgs.at(1).elemType, methodArgs.at(1).metadataTypeName,
                                        pType2Value, &trResultValue, ed)))
            {
                return E_FAIL;
            }

            IfFailRet(GetRealValueWithType(trResultValue, &trTypeValue));
            // The assignment modifies a local variable captured by reference, and
            // that modified value is used by CallOperator when calling CallFunction.
            pType2Value = trTypeValue.GetPtr();

            return S_OK;
        })))
    {
        return S_OK;
    }

    // Try to execute operator with implicit cast for first value.
    return CallOperator([&](std::vector<SigElementType> &methodArgs) {
        if (elemType2 != methodArgs.at(1).elemType || typeName2 != methodArgs.at(1).metadataTypeName)
        {
            return E_FAIL;
        }

        ToRelease<ICorDebugValue> trResultValue;
        if (FAILED(CallCastOperator("op_Implicit", pType1Value, methodArgs.at(0).elemType, methodArgs.at(0).metadataTypeName,
                                    pType1Value, &trResultValue, ed)) &&
            FAILED(CallCastOperator("op_Implicit", pType2Value, methodArgs.at(0).elemType, methodArgs.at(0).metadataTypeName,
                                    pType1Value, &trResultValue, ed)))
        {
            return E_FAIL;
        }

        trTypeValue.Free();
        IfFailRet(GetRealValueWithType(trResultValue, &trTypeValue));
        // The assignment modifies a local variable captured by reference, and
        // that modified value is used by CallOperator when calling CallFunction.
        pType1Value = trTypeValue.GetPtr();

        return S_OK;
    });
}

HRESULT BinaryOperator(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trValue2;
    IfFailRet(GetFrontStackEntryValue(&trValue2, nullptr, evalStack, ed, output));
    evalStack.pop_front();
    ToRelease<ICorDebugValue> trRealValue2;
    CorElementType elemType2 = ELEMENT_TYPE_MAX;
    IfFailRet(GetRealValueWithType(trValue2, &trRealValue2, &elemType2));

    ToRelease<ICorDebugValue> trValue1;
    IfFailRet(GetFrontStackEntryValue(&trValue1, nullptr, evalStack, ed, output));
    evalStack.front().ResetEntry();
    ToRelease<ICorDebugValue> trRealValue1;
    CorElementType elemType1 = ELEMENT_TYPE_MAX;
    IfFailRet(GetRealValueWithType(trValue1, &trRealValue1, &elemType1));

    static std::unordered_map<Parser::SyntaxKind, std::pair<std::string, std::string>> opMap{
        {Parser::SyntaxKind::AddExpression, {"op_Addition", "+"}},
        {Parser::SyntaxKind::SubtractExpression, {"op_Subtraction", "-"}},
        {Parser::SyntaxKind::MultiplyExpression, {"op_Multiply", "*"}},
        {Parser::SyntaxKind::DivideExpression, {"op_Division", "/"}},
        {Parser::SyntaxKind::ModuloExpression, {"op_Modulus", "%"}},
        {Parser::SyntaxKind::RightShiftExpression, {"op_RightShift", ">>"}},
        {Parser::SyntaxKind::LeftShiftExpression, {"op_LeftShift", "<<"}},
        {Parser::SyntaxKind::LogicalAndExpression, {"op_LogicalAnd", "&&"}},
        {Parser::SyntaxKind::LogicalOrExpression, {"op_LogicalOr", "||"}},
        {Parser::SyntaxKind::ExclusiveOrExpression, {"op_ExclusiveOr", "^"}},
        {Parser::SyntaxKind::BitwiseAndExpression, {"op_BitwiseAnd", "&"}},
        {Parser::SyntaxKind::BitwiseOrExpression, {"op_BitwiseOr", "|"}},
        {Parser::SyntaxKind::EqualsExpression, {"op_Equality", "=="}},
        {Parser::SyntaxKind::NotEqualsExpression, {"op_Inequality", "!="}},
        {Parser::SyntaxKind::LessThanExpression, {"op_LessThan", "<"}},
        {Parser::SyntaxKind::GreaterThanExpression, {"op_GreaterThan", ">"}},
        {Parser::SyntaxKind::LessThanOrEqualExpression, {"op_LessThanOrEqual", "<="}},
        {Parser::SyntaxKind::GreaterThanOrEqualExpression, {"op_GreaterThanOrEqual", ">="}}};

    auto findOpName = opMap.find(opcode.kind);
    if (findOpName == opMap.end())
    {
        return E_FAIL;
    }

    auto fillErrorOutput = [&]() -> void
    {
        std::string typeName1 = "unknown";
        MetadataHelpers::GetFQDisplayTypeName(trRealValue1, typeName1);
        std::string typeName2 = "unknown";
        MetadataHelpers::GetFQDisplayTypeName(trRealValue2, typeName2);
        output = "error: Operator '" + findOpName->second.second +
                    "' cannot be applied to operands of type '" + typeName1 + "' and '" + typeName2 + "'";
    };

    if (elemType1 == ELEMENT_TYPE_VALUETYPE || elemType2 == ELEMENT_TYPE_VALUETYPE ||
        elemType1 == ELEMENT_TYPE_CLASS || elemType2 == ELEMENT_TYPE_CLASS)
    {
        if (((elemType1 == ELEMENT_TYPE_VALUETYPE || elemType1 == ELEMENT_TYPE_CLASS) &&
             SUCCEEDED(CallBinaryOperator(findOpName->second.first, trRealValue1, trRealValue1, trRealValue2,
                                          &evalStack.front().trValue, ed))) ||
            ((elemType2 == ELEMENT_TYPE_VALUETYPE || elemType2 == ELEMENT_TYPE_CLASS) &&
             SUCCEEDED(CallBinaryOperator(findOpName->second.first, trRealValue2, trRealValue1, trRealValue2,
                                          &evalStack.front().trValue, ed))))
        {
            return S_OK;
        }

        std::string typeRetName;
        CorElementType elemRetType = ELEMENT_TYPE_MAX;
        ToRelease<ICorDebugValue> trResultValue;
        // Try to implicitly cast struct/class object into primitive type or string.
        if ((PrimitiveTypes::IsPrimitiveType(elemType2) || elemType2 == ELEMENT_TYPE_STRING) && // First is ELEMENT_TYPE_VALUETYPE or ELEMENT_TYPE_CLASS
            SUCCEEDED(GetArgData(trRealValue2, typeRetName, elemRetType)) &&
            SUCCEEDED(CallCastOperator("op_Implicit", trRealValue1, elemRetType, typeRetName, trRealValue1,
                                       &trResultValue, ed)))
        {
            trRealValue1.Free();
            IfFailRet(GetRealValueWithType(trResultValue, &trRealValue1, &elemType1));
            // goto string and primitive types (see code below this 'if' statement scope)
        }
        else if ((PrimitiveTypes::IsPrimitiveType(elemType1) || elemType1 == ELEMENT_TYPE_STRING) && // Second is ELEMENT_TYPE_VALUETYPE or ELEMENT_TYPE_CLASS
                 SUCCEEDED(GetArgData(trRealValue1, typeRetName, elemRetType)) &&
                 SUCCEEDED(CallCastOperator("op_Implicit", trRealValue2, elemRetType, typeRetName, trRealValue2, &trResultValue, ed)))
        {
            trRealValue2.Free();
            IfFailRet(GetRealValueWithType(trResultValue, &trRealValue2, &elemType2));
            // goto string and primitive types (see code below this 'if' statement scope)
        }
        else
        {
            fillErrorOutput();
            return E_INVALIDARG;
        }
    }

    if ((elemType1 == ELEMENT_TYPE_STRING && (elemType2 == ELEMENT_TYPE_STRING || PrimitiveTypes::IsPrimitiveType(elemType2))) ||
        (elemType2 == ELEMENT_TYPE_STRING && (elemType1 == ELEMENT_TYPE_STRING || PrimitiveTypes::IsPrimitiveType(elemType1))))
    {
        auto getString = [](ICorDebugValue *pValue, CorElementType elemType, std::string &strValue) -> HRESULT
        {
            HRESULT Status = S_OK;
            BOOL isNull = FALSE;
            ToRelease<ICorDebugValue> trStrValue;
            if (elemType == ELEMENT_TYPE_STRING)
            {
                IfFailRet(DereferenceAndUnboxValue(pValue, &trStrValue, &isNull));
                if (isNull == TRUE)
                {
                    return S_OK;
                }
                return PrintStringValue(trStrValue, strValue);
            }

            PrimitiveTypes::PrimitiveValue primValue;
            PrimitiveTypes::GetPrimitiveData(pValue, primValue);
            strValue = PrimitiveTypes::ToString(primValue);
            return S_OK;
        };

        std::string string1;
        IfFailRet(getString(trRealValue1, elemType1, string1));
        std::string string2;
        IfFailRet(getString(trRealValue2, elemType2, string2));

        if ((elemType1 == ELEMENT_TYPE_STRING && elemType2 == ELEMENT_TYPE_STRING) &&
            (opcode.kind == Parser::SyntaxKind::EqualsExpression || opcode.kind == Parser::SyntaxKind::NotEqualsExpression))
        {
            PrimitiveTypes::PrimitiveValue result =
                opcode.kind == Parser::SyntaxKind::EqualsExpression ? string1 == string2 : string1 != string2;
            return PrimitiveTypes::CreateICorValue(ed.pThread, result, &evalStack.front().trValue);
        }
        else if (opcode.kind == Parser::SyntaxKind::AddExpression)
        {
            return ed.pEvalExec->CreateString(ed.pThread, string1 + string2, &evalStack.front().trValue);
        }
        else if (elemType1 != ELEMENT_TYPE_BOOLEAN &&
                 (opcode.kind == Parser::SyntaxKind::LogicalAndExpression ||
                  opcode.kind == Parser::SyntaxKind::LogicalOrExpression))
        {
            std::string displayTypeName = "unknown";
            MetadataHelpers::GetFQDisplayTypeName(trRealValue1, displayTypeName);
            output = "error: Cannot implicitly convert type '" + displayTypeName + "' to 'bool'";
            return E_INVALIDARG;
        }
        else
        {
            fillErrorOutput();
            return E_INVALIDARG;
        }
    }

    if (!PrimitiveTypes::IsPrimitiveType(elemType1) || !PrimitiveTypes::IsPrimitiveType(elemType2))
    {
        fillErrorOutput();
        return E_INVALIDARG;
    }

    return PrimitiveTypes::CalculateBinary(opcode.kind, ed.pThread, trRealValue1, trRealValue2, &evalStack.front().trValue, output);
}

HRESULT UnaryOperator(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trValue;
    IfFailRet(GetFrontStackEntryValue(&trValue, nullptr, evalStack, ed, output));
    evalStack.front().ResetEntry(EvalStackEntry::ResetLiteralStatus::No);
    ToRelease<ICorDebugValue> trRealValue;
    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(GetRealValueWithType(trValue, &trRealValue, &elemType));

    static const std::unordered_map<Parser::SyntaxKind, std::pair<std::string, std::string>> opMap{
        {Parser::SyntaxKind::LogicalNotExpression, {"op_LogicalNot", "!"}},
        {Parser::SyntaxKind::BitwiseNotExpression, {"op_OnesComplement", "~"}},
        {Parser::SyntaxKind::UnaryPlusExpression, {"op_UnaryPlus", "+"}},
        {Parser::SyntaxKind::UnaryMinusExpression, {"op_UnaryNegation", "-"}}};

    auto findOpName = opMap.find(opcode.kind);
    if (findOpName == opMap.end())
    {
        return E_FAIL;
    }

    auto fillErrorOutput = [&]() -> void
    {
        std::string displayTypeName = "unknown";
        MetadataHelpers::GetFQDisplayTypeName(trRealValue, displayTypeName);
        output = "error: Operator '" + findOpName->second.second + "' cannot be applied to operand of type '" + displayTypeName + "'";
    };

    if (elemType == ELEMENT_TYPE_VALUETYPE || elemType == ELEMENT_TYPE_CLASS)
    {
        if (SUCCEEDED(CallUnaryOperator(findOpName->second.first, trRealValue, &evalStack.front().trValue, ed)))
        {
            return S_OK;
        }
        else
        {
            fillErrorOutput();
            return E_INVALIDARG;
        }
    }
    else if (!PrimitiveTypes::IsPrimitiveType(elemType))
    {
        fillErrorOutput();
        return E_INVALIDARG;
    }

    return PrimitiveTypes::CalculateUnary(opcode.kind, ed.pThread, trRealValue, &evalStack.front().trValue, output);
}

HRESULT IdentifierName(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &/*output*/, EvalData &/*ed*/)
{
    std::string argString = opcode.str;
    ReplaceInternalNames(argString, true);

    evalStack.emplace_front();
    evalStack.front().identifiers.emplace_back(std::move(argString));
    evalStack.front().editable = true;
    return S_OK;
}

HRESULT GenericName(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    const uint32_t argCount = opcode.count;
    std::string argString = opcode.str;
    std::vector<ToRelease<ICorDebugType>> trGenericValues;
    std::string generics = ">";
    trGenericValues.reserve(argCount);
    for (uint32_t i = 0; i < argCount; i++)
    {
        ToRelease<ICorDebugValue> trValue;
        ToRelease<ICorDebugType> trType;
        ToRelease<ICorDebugValue2> trValue2;
        Status = GetFrontStackEntryValue(&trValue, nullptr, evalStack, ed, output);
        if (Status == S_OK)
        {
            IfFailRet(trValue->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trValue2)));
            IfFailRet(trValue2->GetExactType(&trType));
        }
        else
        {
            IfFailRet(GetFrontStackEntryType(&trType, evalStack, ed, output));
        }
        std::string genericType;
        MetadataHelpers::GetFQDisplayTypeName(trType, genericType);
        generics.insert(0, "," + genericType);
        trGenericValues.emplace_back(trType.Detach());
        evalStack.pop_front();
    }
    generics.erase(0, 1);
    argString += "<" + generics;
    evalStack.emplace_front();
    evalStack.front().identifiers.emplace_back(std::move(argString));
    evalStack.front().trGenericTypeCache = std::move(trGenericValues);
    evalStack.front().editable = true;
    return S_OK;
}

HRESULT InvocationExpression(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    const uint32_t argCount = opcode.count;

    HRESULT Status = S_OK;
    bool idsEmpty = false;
    bool isInstance = true;
    std::vector<ToRelease<ICorDebugValue>> trArgs(argCount);
    // Empty string = that argument wasn't a lambda. A lambda argument's
    // stack entry (see the LambdaExpression handler above) carries no
    // identifiers/value to resolve -- GetFrontStackEntryValue would just
    // fail on it -- so it's captured here instead and handled specially
    // below, once the called method's name is known.
    std::vector<std::string> lambdaArgs(argCount);
    uint32_t tmpArgCount = argCount;
    while (tmpArgCount > 0)
    {
        tmpArgCount--;
        if (evalStack.front().isLambda)
        {
            lambdaArgs.at(tmpArgCount) = evalStack.front().lambdaBody;
            evalStack.pop_front();
            continue;
        }
        IfFailRet(GetFrontStackEntryValue(&trArgs.at(tmpArgCount), nullptr, evalStack, ed, output));
        evalStack.pop_front();
    }

    if (evalStack.front().preventBinding)
    {
        return S_OK;
    }

    assert(!evalStack.front().identifiers.empty()); // We must have at least method name (identifier).

    // TODO local defined function (compiler will create such function with name like `<Calc1>g__Calc2|0_0`)
    const std::string methodDisplayName = evalStack.front().identifiers.back();
    evalStack.front().identifiers.pop_back();

    std::string funcName;
    const std::vector<std::string> genericMethodFQDisplayTypeNames = MetadataHelpers::ConvertDisplayToMetadataName(methodDisplayName, funcName);
    const size_t pos = funcName.find('`');
    if (pos != std::string::npos)
    {
        funcName.resize(pos);
    }

    ICorDebugValue *pForcedThisValue = evalStack.front().trValue == nullptr ? ed.pForcedThisValue : evalStack.front().trValue;
    if (pForcedThisValue == nullptr && evalStack.front().identifiers.empty())
    {
        std::string metadataTypeName;
        idsEmpty = true;
        IfFailRet(ed.pEvaluator->GetFQMDTypeName(ed.pThread, ed.frameLevel, metadataTypeName, isInstance));
        if (isInstance)
        {
            evalStack.front().identifiers.emplace_back("this");
        }
        else
        {
            // Note: <identifiers> usually contains a vector of components of the full name qualification.
            // Anyway, our added component will be correctly processed by Evaluator::ResolveIdentifiers() for
            // that case as it seals all the qualification components into one before using them.
            evalStack.front().identifiers.emplace_back(metadataTypeName);
        }
    }

    ToRelease<ICorDebugValue> trValue;
    ToRelease<ICorDebugType> trType;
    IfFailRet(ed.pEvaluator->ResolveIdentifiers(ed.pThread, ed.frameLevel, pForcedThisValue,
                                                nullptr, evalStack.front().identifiers,
                                                ed.specifier, &trValue, nullptr, &trType));

    // A lambda argument means this can't be a real method call -- there's
    // no .NET delegate to func-eval against. Only specific methods are
    // recognized for this (see EvaluateLinqPredicateMethod/
    // EvaluateLinqWhereMethod/EvaluateLinqSelectMethod/
    // EvaluateLinqSelectManyMethod/EvaluateLinqOrderByMethod); anything
    // else is a clear "not supported" error rather than proceeding into
    // the normal WalkMethods/WalkExtensionMethods dispatch below, which
    // would just fail to find a real overload taking a delegate anyway.
    if (std::any_of(lambdaArgs.begin(), lambdaArgs.end(), [](const std::string &s) { return !s.empty(); }))
    {
        if (argCount != 1 || lambdaArgs.at(0).empty())
        {
            output = "error: lambda expressions are only supported as the single argument to "
                     "Any/All/Count/First/Where/Select/SelectMany/OrderBy/GroupBy";
            return E_NOTIMPL;
        }
        evalStack.front().ResetEntry();
        if (funcName == "Where")
        {
            return EvaluateLinqWhereMethod(lambdaArgs.at(0), trValue.GetPtr(), evalStack.front(), output, ed);
        }
        if (funcName == "Select")
        {
            return EvaluateLinqSelectMethod(lambdaArgs.at(0), trValue.GetPtr(), evalStack.front(), output, ed);
        }
        if (funcName == "SelectMany")
        {
            return EvaluateLinqSelectManyMethod(lambdaArgs.at(0), trValue.GetPtr(), evalStack.front(), output, ed);
        }
        if (funcName == "OrderBy")
        {
            return EvaluateLinqOrderByMethod(lambdaArgs.at(0), trValue.GetPtr(), evalStack.front(), output, ed);
        }
        if (funcName == "GroupBy")
        {
            return EvaluateLinqGroupByMethod(lambdaArgs.at(0), trValue.GetPtr(), evalStack.front(), output, ed);
        }
        return EvaluateLinqPredicateMethod(funcName, lambdaArgs.at(0), trValue.GetPtr(), evalStack.front(), output, ed);
    }

    bool searchStatic = false;
    if (trType != nullptr)
    {
        searchStatic = true;
    }
    else
    {
        CorElementType elemType = ELEMENT_TYPE_MAX;
        IfFailRet(trValue->GetType(&elemType));

        // Boxing built-in element type into value type in order to call methods.
        auto entry = ed.trElementToValueClassMap.find(elemType);
        if (entry != ed.trElementToValueClassMap.end())
        {
            uint32_t cbSize = 0;
            IfFailRet(trValue->GetSize(&cbSize));
            std::vector<uint8_t> elemValue(cbSize, 0);

            ToRelease<ICorDebugGenericValue> trGenericValue;
            IfFailRet(trValue->QueryInterface(IID_ICorDebugGenericValue, reinterpret_cast<void **>(&trGenericValue)));
            IfFailRet(trGenericValue->GetValue(static_cast<void *>(elemValue.data())));

            trValue.Free();
            IfFailRet(ed.pEvalExec->CreateValueType(ed.pThread, entry->second, elemValue.data(), &trValue));
        }

        ToRelease<ICorDebugValue2> trValue2;
        IfFailRet(trValue->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trValue2)));
        IfFailRet(trValue2->GetExactType(&trType));
    }

    std::vector<SigElementType> funcArgs(argCount);
    for (uint32_t i = 0; i < argCount; ++i)
    {
        ToRelease<ICorDebugValue> trValueArg;
        IfFailRet(DereferenceAndUnboxValue(trArgs.at(i).GetPtr(), &trValueArg, nullptr));
        IfFailRet(trValueArg->GetType(&funcArgs.at(i).elemType));

        if (funcArgs.at(i).elemType == ELEMENT_TYPE_VALUETYPE || funcArgs.at(i).elemType == ELEMENT_TYPE_CLASS ||
            funcArgs.at(i).elemType == ELEMENT_TYPE_SZARRAY || funcArgs.at(i).elemType == ELEMENT_TYPE_ARRAY)
        {
            IfFailRet(MetadataHelpers::GetFQMDTypeNameByICorValue(trValueArg, funcArgs.at(i).metadataTypeName));
        }
    }

    std::vector<SigElementType> genericMethodParameters;
    genericMethodParameters.reserve(genericMethodFQDisplayTypeNames.size());
    std::transform(genericMethodFQDisplayTypeNames.begin(), genericMethodFQDisplayTypeNames.end(), std::back_inserter(genericMethodParameters),
                   [&ed](const auto &displayTypeName)
                   {
                       return MetadataHelpers::GetSigElementTypeByDisplayTypeName(ed.pThread, displayTypeName);
                   });

    ToRelease<ICorDebugFunction> trFunc;
    auto walkMethodsCallback = [&](bool isStatic, const std::string &methodName, Evaluator::ReturnElementType &,
                                   std::vector<SigElementType> &methodArgs, const Evaluator::GetFunctionCallback &getFunction) -> HRESULT
    {
        if ((searchStatic && !isStatic) || (!searchStatic && isStatic && !idsEmpty) ||
            funcArgs.size() != methodArgs.size() || funcName != methodName)
        {
            return S_OK; // Return with success to continue walk.
        }

        for (size_t i = 0; i < funcArgs.size(); ++i)
        {
            if (FAILED(ApplyGenericMethodParameters(genericMethodParameters, methodArgs.at(i))) ||
                funcArgs.at(i) != methodArgs.at(i))
            {
                return S_OK; // Return with success to continue walk.
            }
        }

        IfFailRet(getFunction(&trFunc));
        isInstance = !isStatic;

        return S_CAN_EXIT; // Fast exit from the loop.
    };

    ToRelease<ICorDebugType> trResultType;
    IfFailRet(Evaluator::WalkMethods(trType, true, &trResultType, walkMethodsCallback));

    if (trFunc == nullptr)
    {
        IfFailRet(ed.pEvaluator->WalkExtensionMethods(trType, funcName, funcArgs.size(), walkMethodsCallback));
    }

    if (trFunc == nullptr)
    {
        return E_INVALIDARG;
    }

    if (trResultType != nullptr)
    {
        trType = trResultType.Detach();
    }

    const uint32_t realArgsCount = argCount + (isInstance ? 1 : 0);
    std::vector<ICorDebugValue *> pValueArgs;
    pValueArgs.reserve(realArgsCount);

    // Place instance value ("this") if extension or not static method
    if (isInstance)
    {
        pValueArgs.emplace_back(trValue.GetPtr());
    }

    // Add arguments values
    for (uint32_t i = 0; i < argCount; i++)
    {
        pValueArgs.emplace_back(trArgs.at(i).GetPtr());
    }

    // Prepare method's generic types if any
    std::vector<ToRelease<ICorDebugType>> trMethodGenericTypes;
    trMethodGenericTypes.reserve(evalStack.front().trGenericTypeCache.size());
    for (size_t i = evalStack.front().trGenericTypeCache.size(); i > 0; i--)
    {
        // Note: we detach here, since trGenericTypeCache will be cleared at ResetEntry() call anyway.
        trMethodGenericTypes.emplace_back(evalStack.front().trGenericTypeCache.at(i - 1).Detach());
    }

    evalStack.front().ResetEntry();
    Status = ed.pEvalExec->CallFunction(ed.pThread, trFunc, trType.GetPtr(), trMethodGenericTypes.empty() ? nullptr : &trMethodGenericTypes,
                                        pValueArgs.data(), static_cast<uint32_t>(pValueArgs.size()), ed.specifier, &evalStack.front().trValue);

    // CORDBG_S_FUNC_EVAL_HAS_NO_RESULT: Some Func evals will lack a return value, such as those whose return type is void.
    if (Status == CORDBG_S_FUNC_EVAL_HAS_NO_RESULT)
    {
        // We can't create ELEMENT_TYPE_VOID, so, we are forced to use System.Void instead.
        IfFailRet(ed.pEvalExec->CreateValueType(ed.pThread, ed.trVoidClass, nullptr, &evalStack.front().trValue));
    }

    return Status;
}

// ObjectCreationExpression (e.g. `new Guid("...")`, `new Point(1, 2)`) --
// plain constructor calls only, no object/collection initializers (see the
// object_creation_expression parser handler in parser.cpp, which rejects
// those before this ever runs).
HRESULT ObjectCreationExpression(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    const uint32_t argCount = opcode.count;
    HRESULT Status = S_OK;

    std::vector<ToRelease<ICorDebugValue>> trArgs(argCount);
    uint32_t tmpArgCount = argCount;
    while (tmpArgCount > 0)
    {
        tmpArgCount--;
        if (evalStack.front().isLambda)
        {
            output = "error: lambda expressions are not supported as constructor arguments";
            return E_NOTIMPL;
        }
        IfFailRet(GetFrontStackEntryValue(&trArgs.at(tmpArgCount), nullptr, evalStack, ed, output));
        evalStack.pop_front();
    }

    if (evalStack.front().preventBinding)
    {
        return S_OK;
    }

    // The type identifier(s) (e.g. "Guid", "System.Guid", "List<int>") are
    // what's left in the front entry once all constructor arguments have
    // been popped -- same shape InvocationExpression relies on for its
    // "function" entry above, resolved as a *type* rather than a value via
    // GetFrontStackEntryType (the same helper SizeOfExpression uses).
    ToRelease<ICorDebugType> trType;
    IfFailRet(GetFrontStackEntryType(&trType, evalStack, ed, output));

    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(trType->GetType(&elemType));
    if (elemType != ELEMENT_TYPE_CLASS && elemType != ELEMENT_TYPE_VALUETYPE)
    {
        output = "error: 'new' is only supported for class and struct types";
        return E_NOTIMPL;
    }

    std::vector<SigElementType> funcArgs(argCount);
    for (uint32_t i = 0; i < argCount; ++i)
    {
        ToRelease<ICorDebugValue> trValueArg;
        IfFailRet(DereferenceAndUnboxValue(trArgs.at(i).GetPtr(), &trValueArg, nullptr));
        IfFailRet(trValueArg->GetType(&funcArgs.at(i).elemType));

        if (funcArgs.at(i).elemType == ELEMENT_TYPE_VALUETYPE || funcArgs.at(i).elemType == ELEMENT_TYPE_CLASS ||
            funcArgs.at(i).elemType == ELEMENT_TYPE_SZARRAY || funcArgs.at(i).elemType == ELEMENT_TYPE_ARRAY)
        {
            IfFailRet(MetadataHelpers::GetFQMDTypeNameByICorValue(trValueArg, funcArgs.at(i).metadataTypeName));
        }
    }

    // Constructors aren't inherited in C# -- unlike InvocationExpression's
    // method lookup above, this never walks to a base type.
    ToRelease<ICorDebugFunction> trFunc;
    IfFailRet(Evaluator::WalkMethods(trType, false, nullptr,
        [&](bool isStatic, const std::string &methodName, Evaluator::ReturnElementType &,
           std::vector<SigElementType> &methodArgs, const Evaluator::GetFunctionCallback &getFunction) -> HRESULT
        {
            if (isStatic || methodName != ".ctor" || funcArgs.size() != methodArgs.size())
            {
                return S_OK; // Return with success to continue walk.
            }

            for (size_t i = 0; i < funcArgs.size(); ++i)
            {
                if (funcArgs.at(i) != methodArgs.at(i))
                {
                    return S_OK; // Return with success to continue walk.
                }
            }

            IfFailRet(getFunction(&trFunc));
            return S_CAN_EXIT; // Fast exit from the loop.
        }));

    if (trFunc == nullptr)
    {
        std::string typeName;
        MetadataHelpers::GetFQDisplayTypeName(trType, typeName);
        output = "error: '" + typeName + "' has no accessible constructor taking " +
                 std::to_string(argCount) + " argument" + (argCount == 1 ? "" : "s");
        return E_INVALIDARG;
    }

    // Generic type arguments for the type itself (e.g. the `int` in
    // `List<int>`) -- constructor func-evals need these even though the
    // constructor method itself isn't generic.
    std::vector<ToRelease<ICorDebugType>> trTypeParams;
    ToRelease<ICorDebugTypeEnum> trTypeEnum;
    if (SUCCEEDED(trType->EnumerateTypeParameters(&trTypeEnum)))
    {
        ICorDebugType *pCurType = nullptr;
        ULONG fetched = 0;
        while (SUCCEEDED(trTypeEnum->Next(1, &pCurType, &fetched)) && fetched == 1)
        {
            trTypeParams.emplace_back(pCurType);
        }
    }

    std::vector<ICorDebugValue *> pValueArgs;
    pValueArgs.reserve(argCount);
    for (uint32_t i = 0; i < argCount; i++)
    {
        pValueArgs.emplace_back(trArgs.at(i).GetPtr());
    }

    evalStack.front().ResetEntry();
    return ed.pEvalExec->CallConstructor(ed.pThread, trFunc, trTypeParams,
                                         pValueArgs.empty() ? nullptr : pValueArgs.data(),
                                         static_cast<uint32_t>(pValueArgs.size()), &evalStack.front().trValue);
}

HRESULT ElementAccessExpression(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    const uint32_t argCount = opcode.count;
    HRESULT Status = S_OK;

    std::vector<ToRelease<ICorDebugValue>> trIndexValues(argCount);

    uint32_t tmpArgCount = opcode.count;
    while (tmpArgCount > 0)
    {
        tmpArgCount--;
        IfFailRet(GetFrontStackEntryValue(&trIndexValues.at(tmpArgCount), nullptr, evalStack, ed, output));
        evalStack.pop_front();
    }
    if (evalStack.front().preventBinding)
    {
        return S_OK;
    }

    ToRelease<ICorDebugValue> trObjectValue;
    std::unique_ptr<Evaluator::SetterData> setterData;
    IfFailRet(GetFrontStackEntryValue(&trObjectValue, &setterData, evalStack, ed, output));

    ToRelease<ICorDebugValue> trRealValue;
    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(GetRealValueWithType(trObjectValue, &trRealValue, &elemType));

    if (elemType == ELEMENT_TYPE_SZARRAY || elemType == ELEMENT_TYPE_ARRAY)
    {
        std::vector<uint32_t> indexes;
        uint32_t tmpArgCount = opcode.count;
        while (tmpArgCount > 0)
        {
            tmpArgCount--;
            uint32_t index = 0;
            // ICorDebugArrayValue::GetElement expects uint32_t indices
            IfFailRet(PrimitiveTypes::ForceCastToUint(trIndexValues.at(tmpArgCount), index));
            indexes.insert(indexes.begin(), index);
        }
        evalStack.front().trValue.Free();
        evalStack.front().identifiers.clear();
        evalStack.front().setterData = std::move(setterData);
        Status = Evaluator::GetElement(trObjectValue, indexes, &evalStack.front().trValue);
    }
    else
    {
        std::vector<SigElementType> funcArgs(argCount);
        for (uint32_t i = 0; i < argCount; ++i)
        {
            ToRelease<ICorDebugValue> trValueArg;
            IfFailRet(DereferenceAndUnboxValue(trIndexValues.at(i).GetPtr(), &trValueArg, nullptr));
            IfFailRet(trValueArg->GetType(&funcArgs.at(i).elemType));

            if (funcArgs.at(i).elemType == ELEMENT_TYPE_VALUETYPE || funcArgs.at(i).elemType == ELEMENT_TYPE_CLASS)
            {
                IfFailRet(MetadataHelpers::GetFQMDTypeNameByICorValue(trValueArg, funcArgs.at(i).metadataTypeName));
            }
        }

        ToRelease<ICorDebugFunction> trFunc;
        IfFailRet(Evaluator::WalkMethods(trObjectValue, true,
            [&](bool, const std::string &methodName, Evaluator::ReturnElementType &retType,
                std::vector<SigElementType> &methodArgs, const Evaluator::GetFunctionCallback &getFunction) -> HRESULT
            {
                const std::string name = "get_Item";
                const std::size_t found = methodName.rfind(name);
                if (retType.elemType == ELEMENT_TYPE_VOID || found == std::string::npos ||
                    found != methodName.length() - name.length() || funcArgs.size() != methodArgs.size())
                {
                    return S_OK; // Return with success to continue walk.
                }

                for (size_t i = 0; i < funcArgs.size(); ++i)
                {
                    if (funcArgs.at(i).elemType != methodArgs.at(i).elemType || funcArgs.at(i).metadataTypeName != methodArgs.at(i).metadataTypeName)
                    {
                        return S_OK; // Return with success to continue walk.
                    }
                }
                IfFailRet(getFunction(&trFunc));
                return S_CAN_EXIT; // Fast exit from loop, since we already found trFunc.
            }));

        if (trFunc == nullptr)
        {
            return E_INVALIDARG;
        }

        evalStack.front().ResetEntry();
        std::vector<ICorDebugValue *> trValueArgs;
        trValueArgs.reserve(argCount + 1);

        trValueArgs.emplace_back(trObjectValue.GetPtr());

        for (uint32_t i = 0; i < argCount; i++)
        {
            trValueArgs.emplace_back(trIndexValues.at(i).GetPtr());
        }

        ToRelease<ICorDebugValue2> trValue2;
        IfFailRet(trObjectValue->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trValue2)));
        ToRelease<ICorDebugType> trType;
        IfFailRet(trValue2->GetExactType(&trType));

        Status = ed.pEvalExec->CallFunction(ed.pThread, trFunc, trType.GetPtr(), nullptr, trValueArgs.data(),
                                            argCount + 1, ed.specifier, &evalStack.front().trValue);
    }
    return Status;
}

HRESULT ElementBindingExpression(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    const uint32_t argCount = opcode.count;
    HRESULT Status = S_OK;

    std::vector<ToRelease<ICorDebugValue>> trIndexValues(argCount);

    uint32_t tmpArgCount = argCount;
    while (tmpArgCount > 0)
    {
        tmpArgCount--;
        IfFailRet(GetFrontStackEntryValue(&trIndexValues.at(tmpArgCount), nullptr, evalStack, ed, output));
        evalStack.pop_front();
    }
    if (evalStack.front().preventBinding)
    {
        return S_OK;
    }

    ToRelease<ICorDebugValue> trObjectValue;
    std::unique_ptr<Evaluator::SetterData> setterData;
    IfFailRet(GetFrontStackEntryValue(&trObjectValue, &setterData, evalStack, ed, output));

    ToRelease<ICorDebugReferenceValue> trReferenceValue;
    IfFailRet(trObjectValue->QueryInterface(IID_ICorDebugReferenceValue, reinterpret_cast<void **>(&trReferenceValue)));
    BOOL isNull = FALSE;
    IfFailRet(trReferenceValue->IsNull(&isNull));

    if (isNull == TRUE)
    {
        evalStack.front().preventBinding = true;
        return S_OK;
    }

    ToRelease<ICorDebugValue> trRealValue;
    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(GetRealValueWithType(trObjectValue, &trRealValue, &elemType));

    if (elemType == ELEMENT_TYPE_SZARRAY || elemType == ELEMENT_TYPE_ARRAY)
    {
        std::vector<uint32_t> indexes;
        uint32_t tmpArgCount = argCount;
        while (tmpArgCount > 0)
        {
            tmpArgCount--;
            uint32_t index = 0;
            // ICorDebugArrayValue::GetElement expects uint32_t indices
            IfFailRet(PrimitiveTypes::ForceCastToUint(trIndexValues.at(tmpArgCount), index));
            indexes.insert(indexes.begin(), index);
        }
        evalStack.front().trValue.Free();
        evalStack.front().identifiers.clear();
        evalStack.front().setterData = std::move(setterData);
        Status = Evaluator::GetElement(trObjectValue, indexes, &evalStack.front().trValue);
    }
    else
    {
        std::vector<SigElementType> funcArgs(argCount);
        for (uint32_t i = 0; i < argCount; ++i)
        {
            ToRelease<ICorDebugValue> trValueArg;
            IfFailRet(DereferenceAndUnboxValue(trIndexValues.at(i).GetPtr(), &trValueArg, nullptr));
            IfFailRet(trValueArg->GetType(&funcArgs.at(i).elemType));

            if (funcArgs.at(i).elemType == ELEMENT_TYPE_VALUETYPE || funcArgs.at(i).elemType == ELEMENT_TYPE_CLASS)
            {
                IfFailRet(MetadataHelpers::GetFQMDTypeNameByICorValue(trValueArg, funcArgs.at(i).metadataTypeName));
            }
        }

        ToRelease<ICorDebugFunction> trFunc;
        IfFailRet(Evaluator::WalkMethods(trObjectValue, true,
            [&](bool, const std::string &methodName, Evaluator::ReturnElementType &retType,
                std::vector<SigElementType> &methodArgs, const Evaluator::GetFunctionCallback &getFunction) -> HRESULT
            {
                const std::string name = "get_Item";
                const std::size_t found = methodName.rfind(name);
                if (retType.elemType == ELEMENT_TYPE_VOID || found == std::string::npos ||
                    found != methodName.length() - name.length() || funcArgs.size() != methodArgs.size())
                {
                    return S_OK; // Return with success to continue walk.
                }

                for (size_t i = 0; i < funcArgs.size(); ++i)
                {
                    if (funcArgs.at(i).elemType != methodArgs.at(i).elemType || funcArgs.at(i).metadataTypeName != methodArgs.at(i).metadataTypeName)
                    {
                        return S_OK; // Return with success to continue walk.
                    }
                }
                IfFailRet(getFunction(&trFunc));
                return S_CAN_EXIT; // Fast exit from loop, since we already found trFunc.
            }));

        if (trFunc == nullptr)
        {
            return E_INVALIDARG;
        }

        evalStack.front().ResetEntry();
        std::vector<ICorDebugValue *> trValueArgs;
        trValueArgs.reserve(argCount + 1);

        trValueArgs.emplace_back(trObjectValue.GetPtr());

        for (uint32_t i = 0; i < argCount; i++)
        {
            trValueArgs.emplace_back(trIndexValues.at(i).GetPtr());
        }

        ToRelease<ICorDebugValue2> trValue2;
        IfFailRet(trObjectValue->QueryInterface(IID_ICorDebugValue2, reinterpret_cast<void **>(&trValue2)));
        ToRelease<ICorDebugType> trType;
        IfFailRet(trValue2->GetExactType(&trType));

        Status = ed.pEvalExec->CallFunction(ed.pThread, trFunc, trType.GetPtr(), nullptr, trValueArgs.data(),
                                            argCount + 1, ed.specifier, &evalStack.front().trValue);
    }
    return Status;
}

HRESULT NumericLiteralExpression(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    const bool argRealLiteral = (opcode.count == 1);
    const std::string argString = opcode.str;
    CorElementType elemType = ELEMENT_TYPE_MAX;
    std::vector<uint8_t> data;

    HRESULT Status = S_OK;
    IfFailRet(Parser::DetermineNumericTypeAndData(argString, argRealLiteral, elemType, data, output));

    evalStack.emplace_front();
    evalStack.front().literal = true;
    if (elemType == ELEMENT_TYPE_VALUETYPE)
    {
        return ed.pEvalExec->CreateValueType(ed.pThread, ed.trDecimalClass, data.data(), &evalStack.front().trValue);
    }
    else
    {
        return PrimitiveTypes::CreateICorValue(ed.pThread, elemType, data.data(), &evalStack.front().trValue);
    }
}

HRESULT StringLiteralExpression(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &/*output*/, EvalData &ed)
{
    std::string argString = opcode.str;
    ReplaceInternalNames(argString, true);
    evalStack.emplace_front();
    evalStack.front().literal = true;
    return ed.pEvalExec->CreateString(ed.pThread, argString, &evalStack.front().trValue);
}

HRESULT CharacterLiteralExpression(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    WSTRING wStr = to_utf16(opcode.str);
    if (wStr.empty() || wStr.size() > 1)
    {
        output = "Failed to parse character.";
        return E_INVALIDARG;
    }

    WCHAR value = wStr.at(0);
    evalStack.emplace_front();
    evalStack.front().literal = true;
    return PrimitiveTypes::CreateICorValue(ed.pThread, ELEMENT_TYPE_CHAR, &value, &evalStack.front().trValue);
}

HRESULT PredefinedType(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    CorElementType elemType = ELEMENT_TYPE_MAX;
    IfFailRet(Parser::ParsePredefinedType(opcode.str, elemType, output));

    evalStack.emplace_front();

    if (elemType == ELEMENT_TYPE_VALUETYPE)
    {
        return ed.pEvalExec->CreateValueType(ed.pThread, ed.trDecimalClass, nullptr, &evalStack.front().trValue);
    }
    else if (elemType == ELEMENT_TYPE_STRING)
    {
        const std::string emptyString;
        return ed.pEvalExec->CreateString(ed.pThread, emptyString, &evalStack.front().trValue);
    }
    else
    {
        return PrimitiveTypes::CreateICorValue(ed.pThread, elemType, nullptr, &evalStack.front().trValue);
    }
}

HRESULT MemberBindingExpression(const Parser::Opcode &/*opcode*/, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    assert(evalStack.size() > 1);
    assert(evalStack.front().identifiers.size() == 1); // Only one unresolved identifier must be here.
    assert(!evalStack.front().trValue);              // Should be unresolved identifier only front element.

    std::string identifier = std::move(evalStack.front().identifiers.at(0));
    evalStack.pop_front();

    if (evalStack.front().preventBinding)
    {
        return S_OK;
    }

    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trValue;
    std::unique_ptr<Evaluator::SetterData> setterData;
    IfFailRet(GetFrontStackEntryValue(&trValue, &setterData, evalStack, ed, output));
    evalStack.front().trValue = trValue.Detach();
    evalStack.front().identifiers.clear();
    evalStack.front().setterData = std::move(setterData);

    ToRelease<ICorDebugReferenceValue> trReferenceValue;
    IfFailRet(evalStack.front().trValue->QueryInterface(IID_ICorDebugReferenceValue, reinterpret_cast<void **>(&trReferenceValue)));
    BOOL isNull = FALSE;
    IfFailRet(trReferenceValue->IsNull(&isNull));

    if (isNull == TRUE)
    {
        evalStack.front().preventBinding = true;
    }
    else
    {
        evalStack.front().identifiers.emplace_back(std::move(identifier));
    }

    return S_OK;
}

HRESULT SimpleMemberAccessExpression(const Parser::Opcode &/*opcode*/, std::list<EvalStackEntry> &evalStack, std::string &/*output*/, EvalData &/*ed*/)
{
    assert(evalStack.size() > 1);
    assert(!evalStack.front().trValue);                // Should be unresolved identifier only front element.
    assert(evalStack.front().identifiers.size() == 1); // Only one unresolved identifier must be here.

    std::string identifier = std::move(evalStack.front().identifiers.at(0));
    std::vector<ToRelease<ICorDebugType>> trDebugTypes;
    const size_t genericsCount = evalStack.front().trGenericTypeCache.size();
    if (genericsCount > 0)
    {
        trDebugTypes = std::move(evalStack.front().trGenericTypeCache);
    }
    evalStack.pop_front();
    if (!evalStack.front().preventBinding)
    {
        evalStack.front().identifiers.emplace_back(std::move(identifier));
        evalStack.front().trGenericTypeCache.clear(); // We need method's generics only, so remove all previous if exist.
        if (genericsCount > 0)
        {
            evalStack.front().trGenericTypeCache = std::move(trDebugTypes);
        }
    }
    return S_OK;
}

HRESULT QualifiedName(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    return SimpleMemberAccessExpression(opcode, evalStack, output, ed);
}

HRESULT TrueLiteralExpression(const Parser::Opcode &/*opcode*/, std::list<EvalStackEntry> &evalStack, std::string &/*output*/, EvalData &ed)
{
    evalStack.emplace_front();
    evalStack.front().literal = true;
    return CreateBooleanValue(ed.pThread, &evalStack.front().trValue, true);
}

HRESULT FalseLiteralExpression(const Parser::Opcode &/*opcode*/, std::list<EvalStackEntry> &evalStack, std::string &/*output*/, EvalData &ed)
{
    evalStack.emplace_front();
    evalStack.front().literal = true;
    return CreateBooleanValue(ed.pThread, &evalStack.front().trValue, false);
}

HRESULT NullLiteralExpression(const Parser::Opcode &/*opcode*/, std::list<EvalStackEntry> &evalStack, std::string &/*output*/, EvalData &ed)
{
    evalStack.emplace_front();
    evalStack.front().literal = true;
    return CreateNullValue(ed.pThread, &evalStack.front().trValue);
}

HRESULT SizeOfExpression(const Parser::Opcode &/*opcode*/, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    assert(!evalStack.empty());
    HRESULT Status = S_OK;
    uint32_t size = 0;
    void *szPtr = &size;

    if (evalStack.front().trValue != nullptr)
    {
        //  predefined type
        CorElementType elType = ELEMENT_TYPE_MAX;
        IfFailRet(evalStack.front().trValue->GetType(&elType));
        if (elType == ELEMENT_TYPE_CLASS)
        {
            ToRelease<ICorDebugValue> trValue;
            IfFailRet(DereferenceAndUnboxValue(evalStack.front().trValue, &trValue, nullptr));
            IfFailRet(trValue->GetSize(&size));
        }
        else
        {
            IfFailRet(evalStack.front().trValue->GetSize(&size));
        }
    }
    else
    {
        ToRelease<ICorDebugType> trType;
        ToRelease<ICorDebugValue> trValue;
        ToRelease<ICorDebugValue> trValueRef;

        IfFailRet(GetFrontStackEntryType(&trType, evalStack, ed, output));
        if (trType != nullptr)
        {
            CorElementType elType = ELEMENT_TYPE_MAX;
            IfFailRet(trType->GetType(&elType));
            if (elType == ELEMENT_TYPE_VALUETYPE)
            {
                // user defined type (structure)
                ToRelease<ICorDebugClass> trClass;

                IfFailRet(trType->GetClass(&trClass));
                IfFailRet(ed.pEvalExec->CreateValueType(ed.pThread, trClass, nullptr, &trValueRef));
                IfFailRet(DereferenceAndUnboxValue(trValueRef, &trValue, nullptr));
                IfFailRet(trValue->GetSize(&size));
            }
            else
            {
                return E_INVALIDARG;
            }
        }
        else
        {
            // TODO other cases
            return E_NOTIMPL;
        }
    }
    evalStack.front().ResetEntry();
    return PrimitiveTypes::CreateICorValue(ed.pThread, ELEMENT_TYPE_U4, szPtr, &evalStack.front().trValue);
}

HRESULT CoalesceExpression(const Parser::Opcode &/*opcode*/, std::list<EvalStackEntry> &evalStack, std::string &output, EvalData &ed)
{
    HRESULT Status = S_OK;
    ToRelease<ICorDebugValue> trRealValueRightOp;
    ToRelease<ICorDebugValue> trRightOpValue;
    CorElementType elemTypeRightOp = ELEMENT_TYPE_MAX;
    IfFailRet(GetFrontStackEntryValue(&trRightOpValue, nullptr, evalStack, ed, output));
    IfFailRet(GetRealValueWithType(trRightOpValue, &trRealValueRightOp, &elemTypeRightOp));
    auto rightOperand = std::move(evalStack.front());
    evalStack.pop_front();

    ToRelease<ICorDebugValue> trRealValueLeftOp;
    ToRelease<ICorDebugValue> trLeftOpValue;
    CorElementType elemTypeLeftOp = ELEMENT_TYPE_MAX;
    IfFailRet(GetFrontStackEntryValue(&trLeftOpValue, nullptr, evalStack, ed, output));
    IfFailRet(GetRealValueWithType(trLeftOpValue, &trRealValueLeftOp, &elemTypeLeftOp));
    std::string typeNameLeft;
    std::string typeNameRight;

    // TODO implement nullable type support

    // TODO add implementation for object type ?? other
    if ((elemTypeRightOp == ELEMENT_TYPE_STRING && elemTypeLeftOp == ELEMENT_TYPE_STRING) ||
        ((elemTypeRightOp == ELEMENT_TYPE_CLASS && elemTypeLeftOp == ELEMENT_TYPE_CLASS) &&
         SUCCEEDED(MetadataHelpers::GetFQMDTypeNameByICorValue(trRealValueLeftOp, typeNameLeft)) &&
         SUCCEEDED(MetadataHelpers::GetFQMDTypeNameByICorValue(trRealValueRightOp, typeNameRight)) &&
         typeNameLeft == typeNameRight))
    {
        ToRelease<ICorDebugReferenceValue> trRefValue;
        IfFailRet(trLeftOpValue->QueryInterface(IID_ICorDebugReferenceValue, reinterpret_cast<void **>(&trRefValue)));
        BOOL isNull = FALSE;
        IfFailRet(trRefValue->IsNull(&isNull));

        if (isNull == TRUE)
        {
            evalStack.pop_front();
            evalStack.push_front(std::move(rightOperand));
        }
        return S_OK;
    }
    // TODO add processing for parent-child class relationship
    std::string typeName1;
    std::string typeName2;
    IfFailRet(MetadataHelpers::GetFQDisplayTypeName(trRealValueLeftOp, typeName1));
    IfFailRet(MetadataHelpers::GetFQDisplayTypeName(trRealValueRightOp, typeName2));
    output = "error CS0019: Operator ?? cannot be applied to operands of type '" + typeName1 + "' and '" + typeName2 + "'";
    return E_INVALIDARG;
}

HRESULT ThisExpression(const Parser::Opcode &/*opcode*/, std::list<EvalStackEntry> &evalStack, std::string &/*output*/, EvalData &/*ed*/)
{
    evalStack.emplace_front();
    evalStack.front().identifiers.emplace_back("this");
    evalStack.front().editable = true;
    return S_OK;
}

// Pushes a marker entry rather than resolving to a real value -- lambdas
// are only meaningful as an argument to specific methods recognized in
// InvocationExpression, which checks isLambda before attempting the usual
// value resolution (which would fail: there's no real identifier chain
// or value here, just deferred body text -- see the lambda_expression
// parser handler).
HRESULT LambdaExpression(const Parser::Opcode &opcode, std::list<EvalStackEntry> &evalStack, std::string &/*output*/, EvalData &/*ed*/)
{
    evalStack.emplace_front();
    evalStack.front().isLambda = true;
    evalStack.front().lambdaBody = opcode.str;
    return S_OK;
}

} // unnamed namespace

HRESULT EvalStackMachine::Run(ICorDebugThread *pThread, FrameLevel frameLevel, const std::string &expression,
                              std::list<EvalStackEntry> &evalStack, std::string &output)
{
    static const std::unordered_map<Parser::SyntaxKind, std::function<HRESULT(const Parser::Opcode &, std::list<EvalStackEntry> &, std::string &, EvalData &)>> CommandImplementation{
        {Parser::SyntaxKind::IdentifierName, IdentifierName},
        {Parser::SyntaxKind::GenericName, GenericName},
        {Parser::SyntaxKind::InvocationExpression, InvocationExpression},
        {Parser::SyntaxKind::ObjectCreationExpression, ObjectCreationExpression},
        {Parser::SyntaxKind::ElementAccessExpression, ElementAccessExpression},
        {Parser::SyntaxKind::ElementBindingExpression, ElementBindingExpression},
        {Parser::SyntaxKind::NumericLiteralExpression, NumericLiteralExpression},
        {Parser::SyntaxKind::StringLiteralExpression, StringLiteralExpression},
        {Parser::SyntaxKind::CharacterLiteralExpression, CharacterLiteralExpression},
        {Parser::SyntaxKind::PredefinedType, PredefinedType},
        {Parser::SyntaxKind::QualifiedName, QualifiedName},
        {Parser::SyntaxKind::MemberBindingExpression, MemberBindingExpression},
        {Parser::SyntaxKind::SimpleMemberAccessExpression, SimpleMemberAccessExpression},
        {Parser::SyntaxKind::AddExpression, BinaryOperator},
        {Parser::SyntaxKind::MultiplyExpression, BinaryOperator},
        {Parser::SyntaxKind::SubtractExpression, BinaryOperator},
        {Parser::SyntaxKind::DivideExpression, BinaryOperator},
        {Parser::SyntaxKind::ModuloExpression, BinaryOperator},
        {Parser::SyntaxKind::LeftShiftExpression, BinaryOperator},
        {Parser::SyntaxKind::RightShiftExpression, BinaryOperator},
        {Parser::SyntaxKind::BitwiseAndExpression, BinaryOperator},
        {Parser::SyntaxKind::BitwiseOrExpression, BinaryOperator},
        {Parser::SyntaxKind::ExclusiveOrExpression, BinaryOperator},
        {Parser::SyntaxKind::LogicalAndExpression, BinaryOperator},
        {Parser::SyntaxKind::LogicalOrExpression, BinaryOperator},
        {Parser::SyntaxKind::EqualsExpression, BinaryOperator},
        {Parser::SyntaxKind::NotEqualsExpression, BinaryOperator},
        {Parser::SyntaxKind::GreaterThanExpression, BinaryOperator},
        {Parser::SyntaxKind::LessThanExpression, BinaryOperator},
        {Parser::SyntaxKind::GreaterThanOrEqualExpression, BinaryOperator},
        {Parser::SyntaxKind::LessThanOrEqualExpression, BinaryOperator},
        {Parser::SyntaxKind::UnaryPlusExpression, UnaryOperator},
        {Parser::SyntaxKind::UnaryMinusExpression, UnaryOperator},
        {Parser::SyntaxKind::LogicalNotExpression, UnaryOperator},
        {Parser::SyntaxKind::BitwiseNotExpression, UnaryOperator},
        {Parser::SyntaxKind::TrueLiteralExpression, TrueLiteralExpression},
        {Parser::SyntaxKind::FalseLiteralExpression, FalseLiteralExpression},
        {Parser::SyntaxKind::NullLiteralExpression, NullLiteralExpression},
        {Parser::SyntaxKind::SizeOfExpression, SizeOfExpression},
        {Parser::SyntaxKind::CoalesceExpression, CoalesceExpression},
        {Parser::SyntaxKind::ThisExpression, ThisExpression},
        {Parser::SyntaxKind::LambdaExpression, LambdaExpression}
    };

    // Note, internal variables start with "$" and must be replaced before CSharp syntax analyzer.
    // This data will be restored after CSharp syntax analyzer in IdentifierName and StringLiteralExpression.
    std::string fixed_expression = expression;
    ReplaceInternalNames(fixed_expression);

    HRESULT Status = S_OK;
    std::list<Parser::Opcode> stackProgram;
    IfFailRet(Parser::GenerateProgram(fixed_expression, stackProgram, output));

    m_evalData.pThread = pThread;
    m_evalData.frameLevel = frameLevel;

    for (const auto &executionStep : stackProgram)
    {
        auto findStep = CommandImplementation.find(executionStep.kind);
        if (findStep == CommandImplementation.end())
        {
            output = "Invalid syntax kind.";
            Status = E_INVALIDARG;
            break;
        }

        if (FAILED(Status = findStep->second(executionStep, evalStack, output, m_evalData)))
        {
            break;
        }
    }

    switch (Status)
    {
    case CORDBG_E_ILLEGAL_IN_PROLOG:
    case CORDBG_E_ILLEGAL_IN_NATIVE_CODE:
    case CORDBG_E_ILLEGAL_IN_STACK_OVERFLOW:
    case CORDBG_E_ILLEGAL_IN_OPTIMIZED_CODE:
    case CORDBG_E_ILLEGAL_AT_GC_UNSAFE_POINT:
        output = "This expression causes side effects and will not be evaluated.";
        LOGE(log << "Eval error: 0x" << std::setw(hexErrWidth) << std::setfill('0') << std::hex << Status);
        break;
    case COR_E_TIMEOUT:
        output = "Evaluation timed out.";
        break;
    case COR_E_OPERATIONCANCELED:
        output = "Evaluation canceled by user.";
        break;
    case CORDBG_E_CANT_CALL_ON_THIS_THREAD:
        output = "The function evaluation requires all threads to run.";
        break;
    case E_UNEXPECTED:
        output = "Evaluation timed out, but function evaluation can't be completed or aborted. Debuggee has inconsistent state now.";
        break;
    case COR_E_THREADSTATE:
        output = "Thread is in an invalid state for this operation.";
        break;
    case CORDBG_E_DEBUGGING_DISABLED:
        output = "Implicit function evaluation is turned off by the user.";
        break;
    default:
        break;
    }

    return Status;
}

HRESULT EvalStackMachine::EvaluateExpression(ICorDebugThread *pThread, FrameLevel frameLevel, const std::string &expression,
                                             FormatSpecifier specifier, ICorDebugValue *pForcedThisValue,
                                             ICorDebugValue **ppResultValue, std::string &output, bool *editable,
                                             std::unique_ptr<Evaluator::SetterData> *resultSetterData)
{
    HRESULT Status = S_OK;
    std::list<EvalStackEntry> evalStack;
    m_evalData.specifier = specifier;
    m_evalData.pForcedThisValue = pForcedThisValue;
    IfFailRet(Run(pThread, frameLevel, expression, evalStack, output));

    assert(evalStack.size() == 1);

    std::unique_ptr<Evaluator::SetterData> setterData;
    IfFailRet(GetFrontStackEntryValue(ppResultValue, &setterData, evalStack, m_evalData, output));

    if (editable != nullptr)
    {
        *editable = (setterData != nullptr) && (setterData->trSetterFunction == nullptr) ? false /*property don't have setter*/
                                                                                         : evalStack.front().editable;
    }

    if (resultSetterData != nullptr)
    {
        *resultSetterData = std::move(setterData);
    }

    return S_OK;
}

HRESULT EvalStackMachine::SetValueByExpression(ICorDebugThread *pThread, FrameLevel frameLevel, ICorDebugValue *pValue,
                                               const std::string &expression, std::string &output)
{
    HRESULT Status = S_OK;
    std::list<EvalStackEntry> evalStack;
    m_evalData.specifier = FormatSpecifier::None;
    m_evalData.pForcedThisValue = nullptr;
    IfFailRet(Run(pThread, frameLevel, expression, evalStack, output));

    assert(evalStack.size() == 1);

    ToRelease<ICorDebugValue> trValue;
    IfFailRet(GetFrontStackEntryValue(&trValue, nullptr, evalStack, m_evalData, output));

    return ImplicitCast(trValue, pValue, evalStack.front().literal, m_evalData);
}

HRESULT EvalStackMachine::FindPredefinedTypes(ICorDebugModule *pModule)
{
    HRESULT Status = S_OK;
    ToRelease<IUnknown> trUnknown;
    IfFailRet(pModule->GetMetaDataInterface(IID_IMetaDataImport, &trUnknown));
    ToRelease<IMetaDataImport> trMDImport;
    IfFailRet(trUnknown->QueryInterface(IID_IMetaDataImport, reinterpret_cast<void **>(&trMDImport)));

    mdTypeDef typeDef = mdTypeDefNil;
    static const WSTRING strTypeDefDecimal{W("System.Decimal")};
    IfFailRet(trMDImport->FindTypeDefByName(strTypeDefDecimal.c_str(), mdTypeDefNil, &typeDef));
    IfFailRet(pModule->GetClassFromToken(typeDef, &m_evalData.trDecimalClass));

    typeDef = mdTypeDefNil;
    static const WSTRING strTypeDefVoid{W("System.Void")};
    IfFailRet(trMDImport->FindTypeDefByName(strTypeDefVoid.c_str(), mdTypeDefNil, &typeDef));
    IfFailRet(pModule->GetClassFromToken(typeDef, &m_evalData.trVoidClass));

    static const std::vector<std::pair<CorElementType, const WCHAR *>> corElementToValueNameMap{
        {ELEMENT_TYPE_BOOLEAN,  W("System.Boolean")},
        {ELEMENT_TYPE_CHAR,     W("System.Char")},
        {ELEMENT_TYPE_I1,       W("System.SByte")},
        {ELEMENT_TYPE_U1,       W("System.Byte")},
        {ELEMENT_TYPE_I2,       W("System.Int16")},
        {ELEMENT_TYPE_U2,       W("System.UInt16")},
        {ELEMENT_TYPE_I4,       W("System.Int32")},
        {ELEMENT_TYPE_U4,       W("System.UInt32")},
        {ELEMENT_TYPE_I8,       W("System.Int64")},
        {ELEMENT_TYPE_U8,       W("System.UInt64")},
        {ELEMENT_TYPE_R4,       W("System.Single")},
        {ELEMENT_TYPE_R8,       W("System.Double")}
    };

    for (const auto &[elemType, systemTypeName] : corElementToValueNameMap)
    {
        typeDef = mdTypeDefNil;
        IfFailRet(trMDImport->FindTypeDefByName(systemTypeName, mdTypeDefNil, &typeDef));

        assert(m_evalData.trElementToValueClassMap.find(elemType) == m_evalData.trElementToValueClassMap.end());
        m_evalData.trElementToValueClassMap.emplace(elemType, nullptr);
        IfFailRet(pModule->GetClassFromToken(typeDef, &m_evalData.trElementToValueClassMap.at(elemType)));
    }

    return S_OK;
}

} // namespace dncdbg
