import NR15.Tier.MixAggregate
import NR15.Tier.MixProduct
import NR15.Tier.MixContact
/-! Contact and recovery work share a common bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)


namespace Bounds
variable {b} {N R : ℕ} {θ δ : ℝ} (v : b.Bounds N R θ)

include v
theorem height : Digit.height b.a.d.x ≤ R := by have := v.rows;omega
theorem row : Digit.height b.a.d.x + 1 ≤ R := by have := v.rows;omega
theorem list : 2*Digit.height b.a.d.x+2+1 ≤ R := by have := v.rows;omega
theorem dark : b.black α β ≤ R := (b.black_bound α β).trans (by have := v.rows;omega)
theorem len : b.size α β ≤ N := (b.small α β).trans v.width

variable (p : 0 < δ)
include p
theorem enough {m : ℕ} (h : m ≤ N) : (m:ℝ) ≤ Passage.total N R θ δ :=
  Passage.covered _ _ v.scale p h

theorem area {m n : ℕ} (h : m ≤ R) (t : n ≤ N) :
    (m:ℝ) ≤ Passage.total N R θ δ ∧ (n:ℝ) ≤ Passage.total N R θ δ ∧
      (m:ℝ)*n ≤ Passage.total N R θ δ := by
  refine ⟨v.enough p (h.trans v.high),v.enough p t,?_⟩
  rw [mul_comm]
  exact (mul_le_mul (Nat.cast_le.mpr t) (Nat.cast_le.mpr h)
    (by positivity) (by positivity)).trans (Passage.total_le _ _ v.scale p)

theorem fee : 1 ≤ Passage.total N R θ δ := Passage.budget _ _ v.scale p v.high

end Bounds

end Hybrid

namespace Mixer
variable {I : Type*} (a : I → Hybrid F)
  (α : Passes F σ) (β : SignedTerminal.Solver α) (N R : I → ℕ) (θ : I → ℝ) (δ : ℝ)
abbrev bill (i : I) := Passage.total (N i) (R i) (θ i) δ
abbrev maps (i : I) := (a i).gallery α β
abbrev panels (i : I) := (maps a α β i,R i)
abbrev amounts (i : I) := ((a i).a.d.request,(a i).blend α β)
abbrev request (i : I) := (((a i).a.request,(a i).w),R i)
abbrev first (i : I) := Gallery.leftIn (maps a α β i) (R i)
abbrev last (i : I) := Gallery.rightIn (maps a α β i) (R i)
abbrev output (i : I) := (a i).output α β (R i)

variable {N R θ δ} (p : 0 < δ) (v : ∀ i, (a i).Bounds (N i) (R i) (θ i))
include p v
theorem budget : Budget (bill N R θ δ) := fun i => (v i).fee p
theorem first_product :
    Paid F (first a α β R) (fun i => Passage.product (first a α β R i))
      (bill N R θ δ) :=
  Passage.pay_product _ p (fun i => (a i).dark_valid α β (v i) (v i).width)

theorem last_product :
    Paid F (last a α β R) (fun i => Passage.product (last a α β R i))
      (bill N R θ δ) :=
  Passage.pay_product _ p (fun i => (a i).all_valid α β (v i) ((v i).dark α β))

end Mixer
end NR15.Tier.Market
