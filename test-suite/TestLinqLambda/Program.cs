using System;
using System.Linq;

using DbgTest;
using DbgTest.DAP;
using DbgTest.Script;

namespace TestLinqLambda
{
record Item(int Value, string Name, DateOnly Date, Guid Id);

class Program
{
    static void Main(string[] args)
    {
        // first checkpoint (initialization) must provide "init" as id
        Label.Checkpoint("init", "bp_test",
            (Object context) =>
            {
                Context Context = (Context)context;
                Context.Initialize(@"__FILE__:__LINE__");
                Context.Launch(JMC: null, StepFiltering: null, RemoteConsole: false, RemoteConsolePort: 0, @"__FILE__:__LINE__");
                Context.AddBreakpoint(@"__FILE__:__LINE__", "BREAK1");
                Context.SetBreakpoints(@"__FILE__:__LINE__");
                Context.ConfigurationDone(@"__FILE__:__LINE__");

                Context.WasEntryPointHit(@"__FILE__:__LINE__");
                Context.Continue(@"__FILE__:__LINE__");
            });

        Item[] items = new Item[]
        {
            new Item(1, "one", new DateOnly(2020, 1, 1), new Guid("11111111-1111-1111-1111-111111111111")),
            new Item(2, "two", new DateOnly(2021, 2, 2), new Guid("22222222-2222-2222-2222-222222222222")),
            new Item(3, "three", new DateOnly(2022, 3, 3), new Guid("33333333-3333-3333-3333-333333333333")),
        };

        // Pre-existing struct array, materialized by normal program
        // execution (not via func-eval), so tests below can check that
        // NewParameterizedArray's failure for struct element types isn't
        // about the array *type* never having been loaded/instantiated
        // anywhere in the running process.
        DateOnly[] dates = items.Select(i => i.Date).ToArray();
        int datesCount = dates.Length;                                     Label.Breakpoint("BREAK1");

        Label.Checkpoint("bp_test", "finish",
            (Object context) =>
            {
                Context Context = (Context)context;
                Context.WasBreakpointHit(@"__FILE__:__LINE__", "BREAK1");
                Int64 frameId = Context.DetectFrameId(@"__FILE__:__LINE__", "BREAK1");

                // Any/All/Count/First with a lambda predicate.
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "true", "bool", "items.Any(x => x.Value > 2)");
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "false", "bool", "items.All(x => x.Value > 2)");
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "2", "int", "items.Count(x => x.Value > 1)");

                // Where: filters, keeps the source element type (Item, a
                // class) -- no array-of-struct is ever materialized here.
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "{TestLinqLambda.Item[2]}", "TestLinqLambda.Item[]", "items.Where(x => x.Value > 1)");

                // Select projecting to a primitive/string -- always worked,
                // confirms no regression from the struct-array investigation.
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "{int[3]}", "int[]", "items.Select(x => x.Value)");
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "{string[3]}", "string[]", "items.Select(x => x.Name)");

                // Select projecting to a non-primitive struct type
                // (DateOnly): ICorDebugEval2::NewParameterizedArray throws
                // internally (System.ArgumentOutOfRangeException) for any
                // non-primitive value-type array element -- a genuine
                // CoreCLR/mscordbi limitation, not fixable from dncdbg's
                // side (see the comment above DereferenceArrayEvalResult in
                // evalstackmachine.cpp). This must fail cleanly and quickly,
                // not hang or crash the debug session.
                Context.CheckErrorAtRequest(@"__FILE__:__LINE__", frameId, "items.Select(x => x.Date)",
                    "error: 'Select' with a lambda argument could not create the result array for this element type");

                // Where on a receiver that's *already* a non-primitive
                // struct array (DateOnly[], not derived via func-eval --
                // built by plain program execution above) fails the same
                // way, since Where also materializes a new same-typed
                // array. Confirms the failure is about the destination
                // element type, not about whether the array type has been
                // loaded anywhere in the process.
                Context.CheckErrorAtRequest(@"__FILE__:__LINE__", frameId, "dates.Where(x => x.Year > 2000)",
                    "error: 'Where' with a lambda argument could not create the result array for this element type");

                // Select back out of that same struct array to a primitive
                // still works -- isolates the failure to the *destination*
                // element type, not the source.
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "{int[3]}", "int[]", "dates.Select(x => x.Year)");

                // ObjectCreationExpression (`new T(...)`) used *inside* a
                // lambda body -- this needs both the object-creation
                // feature itself and the Evaluator::ResolveIdentifiers fix
                // for type resolution under a lambda's forced-this value
                // (previously, ANY type reference inside a lambda body --
                // not just `new` -- failed outright, since the forced-this
                // branch only ever tried resolving identifiers as members
                // of the loop element, never falling back to a type
                // lookup).
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "{TestLinqLambda.Item[1]}", "TestLinqLambda.Item[]",
                    "items.Where(x => x.Id == new System.Guid(\"22222222-2222-2222-2222-222222222222\"))");
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "{TestLinqLambda.Item[0]}", "TestLinqLambda.Item[]",
                    "items.Where(x => x.Id == new System.Guid(\"00000000-0000-0000-0000-000000000000\"))");

                // Same, bare/unqualified ("Guid" instead of "System.Guid") --
                // exercises MetadataHelpers::FindType's short-name fallback
                // (see TestObjectCreation) combined with the forced-this fix
                // above, together in one expression -- this exact
                // combination is what the user's real motivating QuickWatch
                // expression needed.
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "{TestLinqLambda.Item[1]}", "TestLinqLambda.Item[]",
                    "items.Where(x => x.Id == new Guid(\"22222222-2222-2222-2222-222222222222\"))");

                // GroupBy: materializes System.Tuple<TKey, TSource[]>[] --
                // not a struct like KeyValuePair (see the function comment
                // above EvaluateLinqGroupByMethod in evalstackmachine.cpp
                // for why a struct doesn't work here: the same struct-
                // array-creation CoreCLR limitation documented above).
                // Values 1,2,3 % 2 -> two groups: key 1 = {1,3}, key 0 = {2}.
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId,
                    "{System.Tuple<int, TestLinqLambda.Item[]>[2]}", "System.Tuple<int, TestLinqLambda.Item[]>[]",
                    "items.GroupBy(x => x.Value % 2)");
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "1", "int", "items.GroupBy(x => x.Value % 2)[0].Item1");
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId,
                    "{TestLinqLambda.Item[2]}", "TestLinqLambda.Item[]", "items.GroupBy(x => x.Value % 2)[0].Item2");
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "2", "int", "items.GroupBy(x => x.Value % 2).Length");

                // GroupBy chained with further LINQ on the group array itself.
                Context.GetAndCheckValue(@"__FILE__:__LINE__", frameId, "{int[2]}", "int[]",
                    "items.GroupBy(x => x.Value % 2).Select(g => g.Item1)");

                // Struct key (DateOnly) -- rejected the same way OrderBy
                // rejects it, reusing ExtractOrderByKey/IsSupportedOrderByKeyType.
                Context.CheckErrorAtRequest(@"__FILE__:__LINE__", frameId, "items.GroupBy(x => x.Date)",
                    "error: 'GroupBy' only supports a numeric, bool, char, or string key selector result");

                Context.Continue(@"__FILE__:__LINE__");
            });

        // last checkpoint must provide "finish" as id or empty string ("") as next checkpoint id
        Label.Checkpoint("finish", "",
            (Object context) =>
            {
                Context Context = (Context)context;
                Context.WasExit(0, @"__FILE__:__LINE__");
                Context.DebuggerExit(@"__FILE__:__LINE__");
            });
    }
}
}
