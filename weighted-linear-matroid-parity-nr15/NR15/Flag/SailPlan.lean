import NR15.Flag.Sail
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sail
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
open Ridge

theorem plan_paid {u : ι → Job F} (g : Budget T)
    (h : ∀ i, (count (u i) : ℝ) ≤ T i) :
    Paid F u (plan ∘ u) T := by
  have e : Fixed F (fun w : (Job F × ℕ) × Table =>
      advance w.1.1.1 (trail w.1.1 w.1.2) w.2) := by circuit
  exact Fixed.payScan (show Fixed F (count (F:=F)) by circuit)
    (show Fixed F (fun _ : Job F => blank) by
      exact (Fixed.num 0).pair (((Fixed.num 0).empty).pair
        (((Fixed.num 0).pair (Fixed.bit false)).empty))) e u g h

end NR15.Flag.Aux.Sail
