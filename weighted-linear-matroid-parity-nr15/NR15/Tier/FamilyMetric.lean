import NR15.Tier.FamilyBound
import NR15.Tier.Metric
import NR15.Tier.Separation

/-! Projected metric bound for the actual odd input. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Active Finset Incidence
variable {F R I W : Type} [Field F] [DecidableEq I] [DecidableEq R]
  [Fintype I] [Fintype R]

namespace Exterior
open Augment

theorem general_metric (A : I × Bool → R → F) (odd : Fintype.card R % 2 = 1) :
    Travels F (vector A) (Nat.log 2 (Fintype.card (PairId I R)) + 1) := by
  have p := packed A odd
  let := many I R
  refine (paths (matrix A) p.links p.full).restrict (pad I R) (unpack F I R) ?_
  intro x
  exact (vector_response A x).ratio ((kernel A x).symm.transport (vector_response _ _))

end Exterior

namespace Builder
open NR53 Matrix Ordinary Sum Exterior
variable [Fintype W] [DecidableEq W] {x : Input F}
  (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W)

def depth (x : Input F) :=
  Nat.log 2 (Fintype.card (Augment.PairId (Option (P x)) (Rows (B x)))) + 1

theorem family_travel : Travels F (family K f leg) (depth x) := by
  have m : Fintype.card (Rows (B x)) = 2 * black x + 1 := by simp [B,two_mul]
  have h := Exterior.general_metric (ordinaryPair K f leg) (by omega)
  exact h.restrict (trialPad x) (shared F x) (scalar K f leg)

theorem depth_bound (x : Input F) :
    depth x ≤ Nat.log 2 ((even x).pairs + 1 + (2*black x+3)^2) + 1 := by
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  apply Nat.add_le_add_left
  refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans ?_
  have e : Fintype.card (Augment.Rows (Rows (B x))) = 2*black x+3 := by
    simp [Rows,Augment.Rows,B]
    omega
  rw [Fintype.card_prod,e,sq]

theorem pack_bound {key : Labels x → ℤ} (price : Price key)
    {t : ℕ} {S : Finset (Labels x)} (h : ∀ z ∈ S, z ∈ greedy F (family K f leg) key)
    (d : Separated univ S t) (more : 1 < S.card) : S.card * t ≤ 4*(even x).pairs*depth x := by
  obtain ⟨E,q,b⟩ := family_travel K f leg key price univ
  rw [card_univ,Fintype.card_fin] at b
  rw [mul_assoc]
  exact (packing q h d more).trans (Nat.mul_le_mul_left _ b)

end Builder
end NR15.Tier
