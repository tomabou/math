import FastLDMI.Tier.Dues.Replacement

/-! # A common per-entry allowance and its sum -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Dues
open Surface Sectional Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}
  {w₀ : Reform.Archive K k m} {u₀ M₀ N₀ : ℕ} {C₀ B₀ S₀ T₀ ε : ℝ}
  {g₀ : MM.Kernels} {d₀ : MM.Bank}


def slot (m M b : ℕ) := m + 1 + M^2 + M*b
def work (m M b : ℕ) := (m+1)*slot m M b

section
omit [Field K] [Fintype V] [DecidableEq V]

theorem square (m M b : ℕ) : (m+1)^2 ≤ work m M b := by
  rw [work,pow_two]
  exact Nat.mul_le_mul_left _ (by unfold slot; omega)

theorem step (m M b : ℕ) : 1 ≤ work m M b :=
  (Nat.pow_le_pow_left (by omega : 1 ≤ m+1) 2).trans (square ..)

theorem control (h : k ≤ m) (M b : ℕ) :
    3+k*Pass.visitFee m ≤ 71*work m M b := by
  apply le_trans _ (Nat.mul_le_mul_left _ (square ..))
  unfold Pass.visitFee
  nlinarith [Nat.mul_le_mul_left m h]

theorem meter {P : Fin k → Prop} [DecidablePred P] {cost count : Fin k → ℕ}
    (h : k ≤ m) {M b : ℕ}
    (e : ∀ i, P i → cost i ≤ 2000*slot m M b + 240*(m+1)*count i)
    (c : ∑ i, count i ≤ 10*slot m M b) :
    Pass.fee m P cost ≤ 4500*work m M b := by
  have v : (∑ i, if P i then cost i else 0) ≤
      k*(2000*slot m M b) + 240*(m+1)*(∑ i, count i) := by
    rw [Finset.mul_sum]
    have y := Finset.sum_le_sum (s:=univ) (f:=fun i => if P i then cost i else 0)
      (g:=fun i => 2000*slot m M b + 240*(m+1)*count i)
      (fun i _ => by dsimp only; split; exact e _ ‹_›; exact Nat.zero_le _)
    rw [Finset.sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at y
    exact y
  have x : k*(2000*slot m M b) ≤ 2000*work m M b := by
    rw [work,mul_left_comm 2000 (m+1)]
    exact Nat.mul_le_mul_right _ (h.trans (Nat.le_succ _))
  have u : 240*(m+1)*(∑ i, count i) ≤ 2400*work m M b := by
    exact (Nat.mul_le_mul_left _ c).trans_eq (by unfold work; ring)
  have o := control h M b
  unfold Pass.fee
  omega

theorem fixed (h : k ≤ m) (t : Policy) (b : ℕ) :
    Surface.fee t m k ≤ 320*work m t.threshold b := by
  have u : k*Surface.localFee m t.threshold ≤ 240*work m t.threshold b := by
    rw [work,mul_left_comm 240 (m+1)]
    exact Nat.mul_le_mul (h.trans (Nat.le_succ _)) (by
      unfold Surface.localFee slot; omega)
  have p := control h t.threshold b
  unfold Surface.fee
  omega

end

end
end FastLDMI.Tier.Dues
