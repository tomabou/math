import FastLDMI.Global.Finder.Chop

/-! # Amortized cost of all buckets for one physical chain -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable {A X : Type} {l t u v : List A} {d : List A → ℕ} 
    {M R L a n x y f h c : ℕ}

/-- L is a dyadic size threshold. The per-layer ceiling independent of L
is important for initial and terminal states. -/
def rate (M a L : ℕ) := M^2 * min a (M*L)

theorem rate_le : rate M a L ≤ M^2*a := Nat.mul_le_mul_left _ (min_le_left ..)
theorem rate_le' : rate M a L ≤ M^3*L := by
  unfold rate
  apply (Nat.mul_le_mul_left _ (min_le_right ..)).trans
  exact le_of_eq (by ring)

structure Schedule (A : Type) where
  peaks : ℕ → List A → ℕ
  valid : ∀ L, Peak (peaks L)
  floor : ℕ
  buckets : Finset ℕ

namespace Schedule
variable (s : Schedule A)

def cost (M a L : ℕ) (l : List A) :=
  rate M a L * variation (s.peaks L) s.floor l

def debt (M a : ℕ) (l : List A) :=
  ∑ L ∈ s.buckets, s.cost M a L l

def toll (M a : ℕ) := s.buckets.card*(M^2*a*s.floor)

theorem merge (M a : ℕ) (l t : List A) :
    s.debt M a l + s.debt M a t ≤ s.debt M a (l++t) := by
  simp only [debt,cost,← sum_add_distrib,← mul_add]
  exact sum_le_sum fun L _ => Nat.mul_le_mul_left _ (accrue (s.valid L) _ l t)

theorem cut (M a : ℕ) (l t : List A) :
    s.debt M a (l++t) ≤ s.debt M a l + s.debt M a t + s.toll M a := by
  have fee : s.toll M a = ∑ _ ∈ s.buckets, M^2*a*s.floor := by simp [toll]
  rw [fee]
  simp only [debt,cost,← sum_add_distrib,← mul_add]
  apply sum_le_sum
  intro L _
  apply (Nat.mul_le_mul_left _ (chop (s.valid L) _ l t)).trans
  rw [mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ rate_le) _

theorem cap (M a : ℕ) (l : List A) :
    s.debt M a l ≤ s.buckets.card*(M^2*a*l.length) :=
  (sum_le_sum (s := s.buckets) (g := fun _ => M^2*a*l.length)
    (fun L _ => Nat.mul_le_mul (rate_le (L := L)) (bounded (s.valid L) s.floor l))).trans_eq
      (by simp)

theorem fund {w : A → ℕ} (e : ∀ L ∈ s.buckets, Crosses (s.peaks L) s.floor L R w l) :
    s.debt M a l ≤ s.buckets.card*(M^3*(R*weighted w l)) := by
  have h : s.buckets.card*(M^3*(R*weighted w l)) =
      ∑ _ ∈ s.buckets, M^3*(R*weighted w l) := by simp
  rw [h]
  apply sum_le_sum
  intro L b
  apply (Nat.mul_le_mul_right _ rate_le').trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (paid (s.valid L) (e L b))

end Schedule

end Inventory

end
end FastLDMI.Global.Finder
