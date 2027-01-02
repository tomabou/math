import NR53.InitLabPeriodRange

/-! Track the saved pivot by a bottom index in the actual output arrays of the stack program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
variable {U H : Type} [Fintype U] {B : Family F (Fin n) U} {R : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {μ ρ : Fin n → ℕ}

def pointed (x : Cabinet F) (i k : ℕ) :=
  savedName (x.2 i) (x.1.1.1.1.2.1 i) k

theorem hop_pointer (w : Look R x P) (i : Fin n) (v : TrueDepth (x.2 i.val))
    (b : k ≤ (x.2 i.val).2.1) (g : k ≤ ((hopBack x).2 i.val).2.1) :
    pointed x i.val k = pointed (hopBack x) i.val k := by
  have l := i.isLt.trans_eq w.mid.data.length.symm
  have m := i.isLt.trans_eq w.state.root.data.length.symm
  have a : (hopBack x).1.1.1.1.2.1 i.val = restoredPin ((climb x).2 i.val)
      (pinAt x.1.1.1.1 (contact x) i.val) := by
    change tab 0 (climb x).1.1.1.1.1.1 (fromPin (climb x).1.1.1.1 (climb x).2) i.val = _
    rw [tab_in _ _ l,fromPin,restoredPin]
    change (if _ then _ else tab 0 x.1.1.1.1.1.1 (pinAt x.1.1.1.1 (contact x)) i.val) = _
    rw [tab_in _ _ m]
  have u : (hopBack x).2 i.val = restored ((climb x).2 i.val) :=
    tab_in _ (popAt (climb x).2) l
  unfold pointed
  rw [a,u,w.written]
  rw [u,w.written] at g
  exact mark_written _ _ _ _ _ m b v g

end NR53.Branched.Rescan.Period
