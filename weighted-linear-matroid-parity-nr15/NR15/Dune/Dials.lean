import NR15.Dune.Shadow

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dune

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {T : ι → ℝ}
namespace Placed
variable (u : Placed q f z A P)
include u


variable (w : Look A z P)
include w

theorem destination (p : k < (printed z).1.1) :
    markAt (contact z) k < (printed z).1.1 := by
  let i : Fin n := ⟨k,p.trans_eq u.length⟩
  have a : markAt (contact z) k = (w.guide.point i).val := w.view.pin i
  rw [a,u.length]
  exact Fin.isLt _

theorem none (p : k < (printed z).1.1) (r : l < (printed z).1.1)
    (b : f k = false ∨ f l = false) :
    Front.bend (printed z) (contact z) k l = 0 := by
  rcases b with t|t
  · have e := (u.waits p t).2.2
    simp only [Front.bend,row,arrow,e,u.dead p r (.inl t),u.dead p (u.destination w r) (.inl t),
      zero_mul,mul_zero,sub_zero]
  have e := (u.waits r t).2.2
  simp only [Front.bend,row,arrow,e,u.dead p r (.inr t),u.dead (u.destination w p) r (.inr t),
    zero_mul,mul_zero,sub_zero]

theorem apart (p : k < (printed z).1.1) (r : l < (printed z).1.1)
    (b : (page (printed z) f).2.1 k = (page (printed z) f).2.1 l) :
    markAt (contact z) k = markAt (contact z) l ∨ Front.bend (printed z) (contact z) k l = 0 := by
  by_cases h : f k = false ∨ f l = false
  · exact .inr (u.none w p r h)
  have v := Bool.eq_true_of_not_eq_false (not_or.mp h).1
  have y := Bool.eq_true_of_not_eq_false (not_or.mp h).2
  have c := Islet.names_same (x:=printed z) (f:=f) (i:=k) ⟨p,v⟩ (Islet.main (printed z) f)
  have d := Islet.names_same (x:=printed z) (f:=f) (i:=l) ⟨r,y⟩ (Islet.main (printed z) f)
  exact .inl (Loom.aligned (armed z) _ _ (c.symm.trans (b.trans d)))

theorem quiet : Quiet (printed z) f (contact z) := by
  refine ⟨?_,fun _ p _ r h => u.apart w p (r.trans_le u.shape.width) h⟩
  intro k p l r h
  rcases u.apart w (p.trans_le u.shape.width) r h with y|y <;> simp [turned,y]

theorem valid : Tide.Valid z f := ⟨u.safe,u.closed,u.quiet w⟩

end Placed


end NR15.Dune
