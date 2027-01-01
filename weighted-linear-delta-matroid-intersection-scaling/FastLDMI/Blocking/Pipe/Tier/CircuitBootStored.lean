import FastLDMI.Blocking.Pipe.Tier.CircuitBootRows

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}


variable [Fintype I] [Fintype X] {w : Zone I X K}
    {α : Panel I} {q : Room w.plan.slot} {p : Pad I} {R : Frame I}

namespace Boot

theorem keys_eq (t : Function.Injective w.plan.ord) :
    keys (arrays w).value = (w.plan.baseTable w.T w.matrix).key := by
  funext a
  by_cases h : ∃ i, w.plan.ord i = a
  · obtain ⟨i,rfl⟩ := h
    simp only [keys,hit t,Machine.baseTable,rowTable_get t]
    rfl
  simp only [keys,miss h,Machine.baseTable,rowTable,dif_neg h]
  rfl

theorem rows_eq (t : Function.Injective w.plan.ord) :
    rows (arrays w).value = (w.plan.baseTable w.T w.matrix).val := by
  funext a
  by_cases h : ∃ i, w.plan.ord i = a
  · obtain ⟨i,rfl⟩ := h
    simp only [rows,hit t,Machine.baseTable,rowTable_get t]
    rfl
  simp only [rows,miss h,Machine.baseTable,rowTable,dif_neg h]
  rfl

theorem mark_ok (t : Function.Injective w.plan.ord)
    (u : Palette w.matrix w.sources w.live w.plan.base)
    (r : R.vertices = w.T) (z : R.Admits w.plan.base) (a : X) :
    Describes R p (marks (arrays w).value a)
      ((w.plan.baseTable w.T w.matrix).mask a) := by
  by_cases h : ∃ i, w.plan.ord i = a
  · obtain ⟨i,rfl⟩ := h
    simp only [marks,hit t,Machine.baseTable,rowTable_get t]
    exact initial_ok p u r z i
  simp only [marks,miss h,Machine.baseTable,rowTable,dif_neg h]
  exact .ref (Mask.zero _ _)

theorem admissible (v : Prefix w.matrix w.sources L w.live) (α : Panel I) :
    (α.frame w.sources L w.plan.base w.T).Admits w.plan.base := by
  intro χ h i a j b
  exact h.1 i (sdiff_subset_sdiff v.sub Subset.rfl a)
    j (sdiff_subset_sdiff v.sub Subset.rfl b)

end Boot

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
