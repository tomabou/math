import FastLDMI.Execution.Expression.Address

/-! Indexing each write by its full address preserves both the writing order and the complete list of events. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

variable [DecidableEq I]

theorem scatter_ix (p : I → Evaluation B) (loc : Fin m → I) (s : I → Option B) :
    scatter p (.ix m) loc s =
      let z := walk (fun y i => deposit p y (loc i)) s (List.finRange m)
      ⟨z.value,[Event.load,Event.index,Event.store] ++ z.events⟩ := by
  rw [scatter,untilEnd_eq _ m 0 (zero_add m),countUp_exact]
  rfl

theorem scatter_value (p : I → Evaluation B) (k : Key A) (loc : A → I) (s : I → Option B) :
    (scatter p k loc s).value =
      ((entryCursor k).indices.map loc).foldl (store (fun i => (p i).value)) s := by
  induction k generalizing s with
  | ix m =>
    rw [scatter_ix,← deposit_walk,number_walk_map]
    rfl
  | sum a b u v =>
    rw [scatter,entryCursor,LDMI.Axis.indices,List.map_append,List.foldl_append,
      List.map_map,List.map_map,v,u]
    rfl

theorem scatter_events (p : I → Evaluation B) (k : Key A) (loc : A → I)
    (s : I → Option B) :
    (scatter p k loc s).events = (entryTable k (fun i => p (loc i))).events := by
  induction k generalizing s with
  | ix m =>
    letI := addressEq (numberRange m)
    rw [scatter_ix,entryTable,(numberFill_view _).1,numberFill_single,
      untilEnd_eq _ m 0 (zero_add m),countUp_exact]
    dsimp only
    rw [deposit_trace p loc s (fun _ => none)]
    rfl
  | sum a b u v =>
    rw [scatter,entryTable,v,u]

end FastLDMI.Steps
