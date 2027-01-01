import FastLDMI.Tier.Dues.Windows

/-! # One bound from the marked opening to the final masked sweep -/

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


omit [Field K] [DecidableEq V] [Fintype V] in
theorem adapt (s : k ≤ m) (h : H ≤ 2*t.threshold) (b : ℕ) :
    Forced.fee m k H ≤ 700*work m t.threshold b := by
  have a : 4+(96*(m+1)^2+1+(6+(5+64*(m+k)+k*Forced.rate m k))) ≤ 620*(m+1)^2 := by
    unfold Forced.rate
    nlinarith [Nat.mul_le_mul_left m s]
  have u : 12*m*H^2 ≤ 48*work m t.threshold b := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans
    rw [mul_pow]
    calc
      _ = 48*m*t.threshold^2 := by ring
      _ ≤ 48*(m+1)*slot m t.threshold b :=
        Nat.mul_le_mul (by omega) (by unfold slot; omega)
      _ = _ := by rw [work,mul_assoc]
  have p := square m t.threshold b
  unfold Forced.fee Forced.calcFee
  omega

def solverFee (B C ε : ℝ) (N m k d M u : ℕ) :=
  Trial.cost B C ε N m k d u M .short + Trial.pivotCost B C ε N m k d M u .short

theorem visible (B C ε : ℝ) (N M u : ℕ) (s : k ≤ m) (h : H ≤ 2*t.threshold)
    (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) :
    Visible.price B C ε N M u H t r e D F ≤
      6600*work m t.threshold (degree D F) + solverFee B C ε N m k (degree D F) M u := by
  have a : (GridSize m k+1)^2 ≤ 9*(m+1)^2 := by
    apply (Nat.pow_le_pow_left (show GridSize m k+1 ≤ 3*(m+1) by unfold GridSize; omega) 2).trans
    rw [mul_pow]
    exact le_rfl
  have q := square m t.threshold (degree D F)
  have y := scan s h r e D F
  have l : 6+m*(8+m*15)+20 ≤ 40*(m+1)^2 := by nlinarith
  simp only [Visible.price,Visible.turnFee,solverFee,axis_length r e]
  unfold degree at *
  omega

def bill (B C ε : ℝ) (N m k d M u j : ℕ) :=
  17500*work m M d + solverFee B C ε N m k d M u + Sweep.charge C ε m*m^2*j

def amount (B C ε : ℝ) (N M u j H : ℕ) (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) (o : Adapt.Output K k m) [DecidableEq K] :=
  Pass.fee r.len (live t e D F) (busyRate e F) + 1 +
    (Visible.price B C ε N M u H t r e D F + 1 +
    (4+(Forced.fee m k H + 1 + (2+(Surface.total C ε j t e D F o + 8)))))

variable [DecidableEq K]

theorem amount_le (B C ε : ℝ) (N u j : ℕ) (d : Regular t F) (w : Thin z) (s : k ≤ m)
    (h : H ≤ 2*t.threshold) (y : Replay.Run z r e R X D w₀ W)
    (c : ∑ i, Track.eligible z (pull e D) i ≤ Track.allowance z (pull e D))
    (f : ∑ i, Track.replacement z e D w₀ i ≤ Track.allowance z (pull e D)) :
    amount B C ε N t.threshold u j H t r e D F w₀.plan ≤
      bill B C ε N m k (degree D F) t.threshold u j := by
  have a := adapt s h (degree D F)
  have b := visible B C ε N t.threshold u s h r e D F
  have e₀ := before d w s c
  have f₀ := surface s y f C ε j
  have x := step m t.threshold (degree D F)
  rw [amount,bill,axis_length r e]
  omega

end
end FastLDMI.Tier.Dues
