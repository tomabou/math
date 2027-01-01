# Finite executions at the 18 direct callers of `Pulse.call`

Import [FastLDMI.CallAudit](../FastLDMI/CallAudit.lean) for all the theorems below. Their namespace is `FastLDMI.Audit.Calls`.

[Pulse.Task](../FastLDMI/Pulse/Task.lean) gives a total Lean function for a possibly partial procedure. Each caller has a [`Linked` proof](../FastLDMI/Audit/Calls/Receipt.lean) on its proved input domain. It constructs a finite task execution, records determinism and identifies the enclosing pulse on every such execution. For a proof `h : Linked p x a k r`, the theorem `h.iff z t` gives

```lean
r.val = z ∧ r.time = t ↔
  ∃ y n, p x y n ∧ (k y).1 = z ∧ a + 1 + n + (k y).2 = t
```

Here `a` counts all instructions before dispatch and `1` counts dispatch. A direct return uses `pass y = (y, 0)`. A continuation `follow f` uses the value of `f y` and charges one binding plus its time. The theorem `h.ensures` translates an output predicate and a time bound using the same run. For `pass`, `h.returned` recovers the task judgment on the observed value and the elapsed time less the prefix and dispatch.

Theorem `h.erase` gives a unique paid result whose invocation equals `Pulse.call` **for every fallback value**. The equality holds for the entire pulse. `h.fallback` permits a direct rewrite between any two defaults. These are local theorems with the input hypotheses used by the corresponding correctness proofs. Calls on arbitrary arguments outside those domains may still have no execution.

## Site index

The second column links to each witness proof. The last column gives the exact prefix charge. Its entries exclude dispatch, the task and the continuation.

| Caller | Proof | Source of the execution witness | Prefix |
| --- | --- | --- | ---: |
| `Cove.list` | [`cove_list`](../FastLDMI/Audit/Calls/Cove.lean) | The table links in `Fit` and the virtual set give the collection run via `shrink`. | 0 |
| `Cove.leaf` | [`cove_leaf`](../FastLDMI/Audit/Calls/Cove.lean) | `Fit.good.fetch` at a valid book index. | 0 |
| `Reef.compile` | [`reef_compile`](../FastLDMI/Audit/Calls/Reef.lean) | Dock, valid initial wave, fresh columns and bounded tail give `execute` and `finish`. | 0 |
| `Reef.recover` | [`reef_recover`](../FastLDMI/Audit/Calls/Reef.lean) | Group replay for the selected first cell gives `recover_terminates`. | 0 |
| `Dale.prepare` | [`dale_prepare`](../FastLDMI/Audit/Calls/Dale.lean) | `Gale.run` on the list actually produced by the membership branch. | 12 on membership, 8 otherwise |
| `Dune.plant` | [`dune_plant`](../FastLDMI/Audit/Calls/Dune.lean) | `Dune.run` and the installed extended solver on its verified input. | 0 |
| `Brook.support` | [`brook_support`](../FastLDMI/Audit/Calls/Brook.lean) | A `Built` engine supplies a unique fetch at the given index. | 4 |
| `Brook.compute` | [`brook_compute`](../FastLDMI/Audit/Calls/Brook.lean) | `TJ.Extended.Serves.solve` on the converted input and size bound. | 22 |
| `TS2.Flat.init` | [`flat_init`](../FastLDMI/Audit/Calls/Tables.lean) | `Fetch.builds` for a clean active site of admissible size. | 0 |
| `TS2.Flat.fetch` | [`flat_fetch`](../FastLDMI/Audit/Calls/Tables.lean) | `TF.Good.exists_fetch` at a valid book index. | 0 |
| `TS2.Flat.eval` | [`flat_eval`](../FastLDMI/Audit/Calls/Tables.lean) | Direct graph of the stored engine's result and time. | 0 |
| `TS2.Flat.pour` | [`flat_pour`](../FastLDMI/Audit/Calls/Tables.lean) | `Coordinates.poured` on a clean form. | 0 |
| `TS2.Strip.solve` | [`strip_solve`](../FastLDMI/Audit/Calls/Tables.lean) | `exists_mesh` from the rig, whole sets and clean form. | 0 |
| `TS2.Stitch.query` | [`stitch_query`](../FastLDMI/Audit/Calls/Stitch.lean) | The recursive supply on a legal pair table and bounded weights. | 5 |
| `Platter.issue` | [`issue_link`](../FastLDMI/Audit/Calls/Platter.lean) | The scene's local solver on a permitted matched piece. | 30 |
| `Platter.Concrete.issue` | [`issue_concrete`](../FastLDMI/Audit/Calls/Platter.lean) | Same computation after erasing analysis parameters. | 30 |
| `Platter.query` | [`query_link`](../FastLDMI/Audit/Calls/Platter.lean) | `Batch.execute` composes the paid ordinary selection and resolution. | 38 |
| `Platter.Concrete.query` | [`query_concrete`](../FastLDMI/Audit/Calls/Platter.lean) | The same execution under the functional proof used by the compiler. | 38 |

Three calls have continuations. `Brook.support` converts the list using `Cove.lists`. `Brook.compute` reads the returned engine and its width before `Brook.install`. `TS2.Stitch.query` runs the supplied closing procedure on the recursive answer. All other sites return the subroutine result directly.
