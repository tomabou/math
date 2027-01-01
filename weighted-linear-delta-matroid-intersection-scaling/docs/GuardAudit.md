# Procedure calls in the main proof

After building `FastLDMI`, `FastLDMI.Invocation` and `FastLDMI.CallAudit`, run `lake env lean -DautoImplicit=false GuardAudit.lean`. The audit imports [FastLDMI](../FastLDMI.lean), [Invocation](../FastLDMI/Invocation.lean) and [CallAudit](../FastLDMI/CallAudit.lean). Its results are diagnostics. The main theorem does not import or assume the checker.

[GuardAudit.lean](../GuardAudit.lean) walks the dependency graphs in the elaborated `FastLDMI` and `LDMI` declarations.

* From `Executes` it follows definitions, opaque values, inductive constructors and constructor types, skipping theorem bodies. It checks the list of 18 direct callers, checks each has one fully applied occurrence of `Pulse.call`, and matches each with a [finite-run witness](Calls.md).
* From [`Gate.Finishes`](../FastLDMI/Gate/Finish.lean) it also checks [`Gate.View.Flow.send`](../FastLDMI/Gate/View/Flow.lean) and its use of the partial call rule through `send_paid`. The [view proof](../FastLDMI/Gate/View/Verified.lean) recovers a finite execution for the actual arguments to the view constructor. The main proof must use `Paid.form_word`, `prepared`, [`Traces.trace` and `Traces.call_list`](../FastLDMI/Gate/Traces/Main.lean) and the equivalence for `Built`.
* From `ServiceSteps.fee` the walk requires the expanded [cache search](Demand.md) to contain the dispatcher `Audit.DemandTrace.dispatch` and checks its fully applied use of `Pulse.call`. The [dispatch proof](../FastLDMI/ServiceSteps/Bounded.lean) is both an actual use of the guarded call rule and a certificate for the corresponding operands. It gives the same response as the original query. Its time leaves exactly 38 scalar operations in the outer query.
* From `weighted_linear_delta_matroid_intersection` it follows bodies of definitions, opaque values and theorems. The checker looks for the original 16 reachable proofs and the additional search proof whose statements mention their corresponding callers. Each proof body must contain a fully applied `Pulse.call_run` or `Pulse.call_under`. The last argument supplies a finite execution or an execution within a bound. The [rules themselves](../FastLDMI/Pulse/Task.lean) use that evidence to select a paid result. The check flags unfamiliar direct uses of `Pulse.call` in reachable proofs. Alongside the checked proofs it allows their generated auxiliaries, unfolding equations at the listed sites, the simplifier's congruence law for `Pulse.call`, and the two access rules. It also flags unfamiliar direct uses of the private `Pulse.result` and its defining equation. The supplementary witnesses play no role in reaching these proofs.

The second walk starts at the [public theorem](../FastLDMI/Main.lean) itself. It includes the choice of parameters with their [matrix certificates](Tables.md), the uniform specialization at the physical routines and the transfer to the instruction sequence.

## The two copies after erasing parameters

[Platter.Piece.issued](../FastLDMI/Platter/Issue.lean) obtains a finite local run from the scene, the storage and layout invariants, and the nontrivial pair. [Platter.assemble](../FastLDMI/Platter/Query.lean) uses `Batch.execute` to combine the search run and resolution run. Both pass that evidence to `Pulse.call_under`.

`erased_issue` and `erased_query` in this audit prove equality by `rfl` for the entire pulse at each site, including its time. They hold for every argument after replacing the plan by its erasure and the compressed solver proof by the corresponding proof of determinism. The checker requires both [`Platter.Concrete.search_eq`](../FastLDMI/Global/Concrete/Search.lean) and [`Global.Concrete.root_eq`](../FastLDMI/Global/Concrete/Root.lean) on the main proof graph.

## Delayed and projected calls

[`Brook.support`](../FastLDMI/Brook/Fetch.lean) returns a function. Both the stub list and [a successful search](../FastLDMI/Brook/Ask.lean) carry `Built.pull` for its eventual invocation. [`Basin.read`](../FastLDMI/Basin/Main.lean) names the value of a recovered set for specifications. The [executed unpacking](../FastLDMI/Cove/Lookup.lean) binds the paid `Reef.recover` pulse. Its time proof uses [`Atoll.Relay.replay`](../FastLDMI/Atoll/Relay.lean), which invokes [`Reef.Group.restore`](../FastLDMI/Reef/Recover.lean).

## Reversing the abstraction

The same check imports the [parameterized program](PartialCalls.md) and walks its operational and proof dependencies again. It rejects residual dependencies on the original partial call, the private result function, the fixed resolver or the original termination lemma. The sites must agree one for one with the 18 original sites. The diagnostic removes the additional argument and restores the original constants, then compares the recovered types and definition and theorem bodies with the original Lean expressions. It includes the separate proof of a uniform coefficient under changes of the partial call interpretation.

## Scope

A declaration reference is a syntactic dependency. The walk can see proof arguments inside definitions and does not determine which branch runs. It does not itself prove a new invariant about every dynamic call stack. The Lean proofs at the individual sites establish the finite runs under their own hypotheses. Outside those hypotheses the totalized definition can still use its default.

## Positive dispatch time

[ServiceSteps.task_pos](../FastLDMI/ServiceFees/Entry.lean) uses only the cost projection of the private completion in the proof that the charge is at least one. The additional check `inspectFloor` requires this to be a theorem outside the execution and fee definitions. It checks that the private function has exactly one occurrence, under a cost projection used as the right summand in `Nat.add_pos_left`. It also checks all references in the proof against the expected declarations. The argument for finite termination on actual calls is still checked separately.


## Actual operands of root searches

The dependency check for the main theorem also requires [the restricted run](../FastLDMI/Gate/Restricted.lean), the transfer to [all issued words](../FastLDMI/Gate/Roster.lean), [finite procedure executions](../FastLDMI/Gate/Receipt.lean), the ordered [typed replies](../FastLDMI/Gate/Replies.lean), their [conservation law](../FastLDMI/Gate/Fact.lean), and [alignment](../FastLDMI/Audit/Pair24/Joint.lean) to be reachable from the proof itself. [Gate.Guaranteed](../FastLDMI/Gate/Guaranteed.lean) provides the corresponding conclusions for every legal input.
