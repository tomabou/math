import FastLDMI.DTree.Major

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # A concrete slot layout with no raw alternatives of the heavy child -/

open Arms.Dag MM Blocking.Emit
variable {j : I} {u : Index I} {v : Index V}

namespace Split
variable {x : Split g}


def lookup (x : Split g) (i : I) (y : Part g i) : Raw g x.major :=
  if n : i = x.major then none else some ⟨y.val,fun e => n (y.property.symm.trans e)⟩

def decode (x : Split g) (h : V) : Raw g x.major → V
  | none => h
  | some i => i.val

def configure (x : Split g) (u : Index I) :
    Result (Index (Axes Bool I) × Online.Layout g Bool (Raw g x.major)) :=
  let o := u.double
  let r := x.light.some
  let y := u.add r.value
  let z := o.value.add y.value
  ⟨(o.value,⟨z.value,x.rows,x.lookup⟩),o.cost+r.cost+y.cost+z.cost+steps
    [.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,
      .read,.write,.write,.write,.write]⟩

omit [DecidableEq V] [Fintype I] in
theorem valid (x : Split g) (u : Index I) (h : V) :
    ∀ i ≠ x.major, ∀ y, x.decode h ((x.configure u).value.2.lookup i y) = y.val := by
  intro i n y
  change x.decode h (x.lookup i y) = _
  rw [lookup,dif_neg n]; rfl

omit [DecidableEq V] in
theorem configure_slots (x : Split g) (u : Index I) (a : Heads g) :
    (x.configure u).value.2.slots.len ≤ 6*(small g+1) := by
  rw [Index.length,← x.largest.side_eq]
  exact slots_le a _

omit [DecidableEq V] in
theorem configure_cost (x : Split g) (u : Index I) (a : Heads g) :
    (x.configure u).cost ≤ 400*(small g+1) := by
  have e := groups_le a x.major
  have t := u.double_cost
  have s := x.light.some_cost
  have q := u.add_cost x.light.some.value
  have r := u.double.value.add_cost (u.add x.light.some.value).value
  simp only [Index.length,Axes,Fintype.card_sum,Fintype.card_option,
    Fintype.card_bool] at t s q r
  simp only [configure,steps,List.length_cons,List.length_nil,← x.largest.side_eq]
  unfold side at *
  omega

end Split

end
end FastLDMI.DTree
