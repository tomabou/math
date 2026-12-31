import NR53.PeelCosts

/-! A dense classifier implemented by scalar scans. The flagged pass itself is linear in the record count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce.Peel
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
variable [DecidableEq F] {X : Type} {ι : Type*} {T : ι → ℝ}
  {j l p : ℕ} {μ : Fin n → Fin n} {π : Fin n → ℤ} {c h : Fin n}
variable {width ix jy : X → ℕ} {ixs : X → Item F} {tag : X → Bool × ℕ} {box : X → State F}
  {bd : X → Flip.Board F} {mp : X → Mem (ℕ × F × F)} {addr : X → Ids}

abbrev Flow (F : Type) := ℕ × Replace.Packet F × Mem ℤ

end NR53.Branched.Reduce.Peel
