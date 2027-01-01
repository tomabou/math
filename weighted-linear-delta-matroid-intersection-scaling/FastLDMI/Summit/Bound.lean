import FastLDMI.Summit.Run

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}
variable [DecidableEq K]
variable {S₁ S₂ : ℝ}


def chargeRate (β R : ℕ) := 8 * (640000 * β * (R+1)^3 + Hill.coeff β R + 100)

theorem cube {m : ℕ} (sz : Tier.Service.Size m N M u) :
    M^3 ≤ 4*N*M := by rw [pow_succ];exact Nat.mul_le_mul_right _ sz.height

theorem flat_le (sz : Tier.Service.Size n N M u) :
    flat β R M n ≤ chargeRate β R * N * M * N := by
  obtain ⟨_,e,d⟩ := DTree.Admission.small sz
  have j : n+1 ≤ N*M*N :=
    d.trans ((Nat.le_mul_of_pos_right _ (show 0 < M from by have := sz.high;omega)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < N by omega)))
  unfold flat chargeRate
  calc
    _ ≤ 100*(N*M*N)+Hill.coeff β R*(4*N*M*(N+N)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ j) (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (cube sz) (Nat.add_le_add e (by omega))))
    _ ≤ _ := by ring_nf;omega

theorem cost_le (sz : Tier.Service.Size n N M u)
    (g : Reframe.Costed n N M β (R+1) b c ε) (t : Finset T) (d : Finset I) :
    cost b c ε N M R β n (axes t d).card u ≤
      chargeRate β R * N * M * (M+t.card+d.card) := by
  have h := g.estimate (axes t d).card u
  have h₁ : 100*(n+1) ≤ 500*(n+1)^2 := by nlinarith
  let P := (axes t d).card
  have h₂ : M+P ≤ 2*(M+t.card+d.card) := by simp only [P,axes_card];omega
  unfold cost
  calc
    _ ≤ 640000*Reframe.allowance β (R+1) M P + price β R M P := by
      exact Nat.add_le_add_right ((Nat.add_le_add_right
        (h₁.trans (Nat.le_add_right ..)) _).trans h) _
    _ = (640000*β*(R+1)^3 + Hill.coeff β R)*(M^3*(M+P)) := by
      unfold Reframe.allowance price
      ring
    _ ≤ (640000*β*(R+1)^3 + Hill.coeff β R)*(4*N*M*(2*(M+t.card+d.card))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (cube sz) h₂)
    _ ≤ _ := by unfold chargeRate;ring_nf;omega


end
end FastLDMI.Summit
