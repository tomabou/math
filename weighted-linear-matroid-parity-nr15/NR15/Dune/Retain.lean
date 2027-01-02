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


theorem range (i : Fin n) : i.val < (printed z).1.1 := i.isLt.trans_eq u.length.symm

theorem install_off (t : f i.val = false) : (climb z).2 i.val = (false,z.2 i.val) := by
  have p := u.range i
  change tab (false,blankPile F) (printed z).1.1
    (fun j => install (blocked (printed z) (contact z)) (printed z) (contact z)
      (elapsed z) j (z.2 j)) i.val = _
  rw [tab_in _ _ p]
  obtain ⟨b,c,_⟩ := u.waits p t
  simp [install,b,c]

theorem hub_off (t : f i.val = false) :
    (printed (hopBack z)).2.1 i.val = (printed z).2.1 i.val := by
  have p := u.range i
  change tab 0 (printed z).1.1 (fromPin (climb z).1.1.1.1 (climb z).2) i.val = _
  rw [tab_in _ _ p,fromPin,u.install_off t,ite_eq_right (show false ≠ true by decide)]
  change tab 0 (printed z).1.1 (pinAt (printed z) (contact z)) i.val = _
  rw [tab_in _ _ p,pinAt,ite_eq_right (Bool.not_eq_true _ |>.mpr (u.waits p t).1)]

theorem src_off (t : f i.val = false) : (printed (hopBack z)).2.2.2 i.val = 0 := by
  have p := u.range i
  change tab 0 (printed z).1.1
      (undoRow (climb z).1.1.1.1 (climb z).2 (climb z).1.1.1.1.2.2.2) i.val = 0
  rw [tab_in _ _ p,undoRow,scaleBack,u.install_off t,ite_eq_right (show false ≠ true by decide),
    zero_mul,add_zero]
  change tab 0 (printed z).1.1 (raySource (printed z) (contact z)) i.val = 0
  rw [tab_in _ _ p,raySource,(u.waits p t).2.2,zero_mul,sub_zero,u.source _ t]

theorem pile_off (t : f i.val = false) : (hopBack z).2 i.val = z.2 i.val := by
  change tab (blankPile F) (printed z).1.1 (popAt (climb z).2) i.val = _
  rw [tab_in _ _ (u.range i),popAt,u.install_off t]
  rfl

theorem price_off (t : f i.val = false) :
    (hopBack z).1.1.1.2 i.val = z.1.1.1.2 i.val := by
  change tab 0 (printed z).1.1
    (fun j => z.1.1.1.2 j + (elapsed z:ℤ)*rateAt (contact z) j) i.val = _
  rw [tab_in _ _ (u.range i),(u.waits (u.range i) t).2.1,mul_zero,add_zero]

theorem next (w : Look A z P) : Placed q f (hopBack z) w.peel.hubs w.peel.parts := by
  refine ⟨⟨u.partition.step w,u.scope,?_,fun _ t => u.src_off t⟩,w.next⟩
  intro i j e b
  rw [u.hub_off b,u.hub_off ((u.scope _ _ e).symm.trans b)]
  exact u.asleep _ _ e b

end Placed


end NR15.Dune
