import FastLDMI.DTree.Combined

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Light and heavy children -/

open Arms.Dag MM Blocking.Emit
variable {j : I} {u : Index I} {v : Index V}


abbrev Side (g : V → I) (j : I) := {i : V // g i ≠ j}
abbrev Raw (g : V → I) (j : I) := Option (Side g j)

def side (g : V → I) (j : I) := Fintype.card (Side g j)
def small (g : V → I) := Fintype.card V - univ.sup (fun i => Fintype.card (Part g i))

def Largest (g : V → I) (j : I) :=
  ∀ i, Fintype.card (Part g i) ≤ Fintype.card (Part g j)

omit [DecidableEq V] [Fintype I] in
theorem side_sub (g : V → I) (j : I) :
    side g j = Fintype.card V - Fintype.card (Part g j) :=
  Fintype.card_subtype_compl (fun i => g i = j)

omit [DecidableEq V] [Fintype I] in
theorem side_le (g : V → I) (j : I) : side g j ≤ Fintype.card V :=
  Fintype.card_subtype_le _

omit [DecidableEq V] in
theorem Largest.side_eq (m : Largest g j) : side g j = small g := by
  rw [small,side_sub]
  congr 1
  exact le_antisymm (le_sup (f:=fun i => Fintype.card (Part g i)) (mem_univ j))
    (Finset.sup_le fun i _ => m i)

omit [DecidableEq V] in
theorem groups_le (a : Heads g) (j : I) : Fintype.card I ≤ side g j + 1 := by
  have t : Fintype.card {i : I // i ≠ j} ≤ side g j := by
    let f : {i : I // i ≠ j} → Side g j :=
      fun i => ⟨(a i.val).val,by rw [(a _).property]; exact i.property⟩
    apply Fintype.card_le_of_injective f
    intro i k p
    apply Subtype.ext
    have e := congrArg (fun s : Side g j => g s.val) p
    change g (a i.val).val = g (a k.val).val at e
    rw [(a _).property,(a _).property] at e
    exact e
  rw [Fintype.card_subtype_compl (fun i => i = j)] at t
  have y : Fintype.card {i : I // i = j} = 1 := by
    exact Fintype.card_eq_one_iff.mpr ⟨⟨j,rfl⟩,fun x => Subtype.ext x.property⟩
  rw [y] at t
  omega

omit [DecidableEq V] in
theorem slots_le (a : Heads g) (j : I) :
    Fintype.card (Slots Bool I (Raw g j)) ≤ 6*(side g j + 1) := by
  simp only [Slots,Axes,Raw,Fintype.card_sum,Fintype.card_option,Fintype.card_bool]
  have t := groups_le a j
  unfold side at *
  omega

abbrev Rows (g : V → I) := ∀ i, Index (Part g i)

def sectionList (v : Index V) (g : V → I) (i : I) :=
  v.filter (fun k => g k = i)
    (fun k => ⟨decide (g k = i),steps [.read,.read,.read,.jump,.write]⟩)
    (fun _ => decide_eq_true_iff)

def subsetList (v : Index V) (g : V → I) (i : I) :=
  v.filter (fun k => g k ≠ i)
    (fun k => ⟨decide (g k ≠ i),steps [.read,.read,.read,.jump,.write]⟩)
    (fun _ => decide_eq_true_iff)

def rows (u : Index I) (v : Index V) (g : V → I) :=
  u.typed (fun i => (sectionList v g i).value) (sectionList v g)

omit [DecidableEq V] [Fintype V] [Fintype I] in
theorem section_cost (v : Index V) (g : V → I) (i : I) :
    (sectionList v g i).cost ≤ 7+15*v.len :=
  Index.filter_cost (n:=5) _ _ _ _ (fun _ => le_rfl)

omit [DecidableEq V] [Fintype V] [Fintype I] in
theorem subset_cost (v : Index V) (g : V → I) (i : I) :
    (subsetList v g i).cost ≤ 7+15*v.len :=
  Index.filter_cost (n:=5) _ _ _ _ (fun _ => le_rfl)

omit [DecidableEq V] [Fintype V] in
theorem rows_cost (u : Index I) (v : Index V) (g : V → I) :
    (rows u v g).cost ≤ 9+(20+15*v.len)*u.len := by
  unfold rows
  rw [(u.typed_ok _ _ _ (fun _ => rfl)).2]
  have k := sum_le_sum (s:=(univ : Finset I)) (fun i _ => section_cost v g i)
  rw [sum_const,card_univ,smul_eq_mul,← u.length] at k
  nlinarith only [k]

end
end FastLDMI.DTree
