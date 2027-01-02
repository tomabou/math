import NR15.Volume.Price

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}


theorem main_product (q : K ≤ N) (s : t ≤ N) (e : 1 ≤ N) (r : l ≤ N) :
    (K+t+2)*(t+logFactor K+2+l*(4+5)) ≤
      50*logFactor N*(N*(t+1)+K*l) := by
  have w : K+t+2 ≤ 4*N := by omega
  have x : (K+t+2)*l ≤ 2*(N*(t+1)+K*l) := by
    nlinarith [Nat.mul_le_mul_left t r]
  have h : 1 ≤ logFactor N := logFactor_pos N
  have a : 4*N*(t+logFactor N+2) + 2*(N*(t+1)+K*l)*9 ≤
      50*logFactor N*(N*(t+1)+K*l) := by
    have f : N*logFactor N ≤ logFactor N*(N*(t+1)+K*l) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by rw [mul_add,mul_one]; omega)
    nlinarith [Nat.mul_le_mul_right (N*(t+1)+K*l) h,Nat.zero_le (K*l),Nat.zero_le (N*t)]
  apply le_trans _ a
  rw [mul_add,←mul_assoc _ l]
  exact Nat.add_le_add (Nat.mul_le_mul w (by have := logFactor_mono q; omega))
    (Nat.mul_le_mul_right _ x)

def work (N t K l V H D : ℕ) := N*(t+1) + K*l + V*l + N*H*D

theorem rough (q : K ≤ N) (s : t ≤ N) (e : 1 ≤ N) (r : l ≤ N)
    (w : n ≤ N) (g : u ≤ N) (V H D : ℕ) :
    loopBill n t + Rim.loose u l t V + (u+1)*(t+1) + 2*Shear.shortBill K l t H N 4 D ≤
      128 * logFactor N * work N t K l V H D := by
  have x := main_product q s e r
  have y : loopBill n t + Rim.loose u l t V + (u+1)*(t+1) ≤ 8*(N*(t+1))+V*l := by
    unfold loopBill Rim.loose
    nlinarith [Nat.mul_le_mul_right t w,Nat.mul_le_mul_right t g]
  have h : 1 ≤ logFactor N := logFactor_pos N
  unfold Shear.shortBill work
  have g₁ : logFactor N*(N*(t+1)+K*l) ≤ logFactor N*(N*(t+1)+K*l+V*l+N*H*D) :=
    Nat.mul_le_mul_left _ (by omega)
  linarith [Nat.mul_le_mul_right (N*(t+1)+K*l+V*l+N*H*D) h, Nat.zero_le (K*l),
    Nat.zero_le (N*t),Nat.zero_le (V*l),Nat.zero_le (N*H*D)]


end NR15.Volume
