import FastLDMI.Tier.Dues.Rates

/-! # Charge sparse work to the old and new support accounts -/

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


def degree (D : Finset (Fin m)) (F : Jobs V K k) := D.card+(mandatory F k).card

variable [DecidableEq K]

theorem before (d : Regular t F) (w : Thin z) (s : k ≤ m)
    (c : ∑ i, Track.eligible z (pull e D) i ≤ Track.allowance z (pull e D)) :
    Pass.fee m (live t e D F) (busyRate e F) ≤
      4500*work m t.threshold (degree D F) := by
  refine meter s ?_ (c.trans (allowance z e D (Nat.le_add_right _ _)))
  intro i u
  exact busy_bound (touches u).1 s (spread_width (k+k) d w u) _

theorem after (s : k ≤ m) (u : Replay.Run z r e R X D w₀ W)
    (c : ∑ i, Track.replacement z e D w₀ i ≤ Track.allowance z (pull e D)) :
    Pass.fee m (live t e D F) (Surface.fullFee t w₀.plan) ≤
      4500*work m t.threshold (degree D F) := by
  refine meter s ?_ (c.trans (allowance z e D (Nat.le_add_right _ _)))
  intro i v
  exact full_bound m _ _ (replacement_width u v)

theorem surface (s : k ≤ m) (u : Replay.Run z r e R X D w₀ W)
    (c : ∑ i, Track.replacement z e D w₀ i ≤ Track.allowance z (pull e D)) (C ε : ℝ) (j : ℕ) :
    Surface.total C ε j t e D F w₀.plan + 8 ≤
      5600*work m t.threshold (degree D F) + Sweep.charge C ε m*m^2*j := by
  have p := fixed s t (degree D F)
  have q := square m t.threshold (degree D F)
  have v := step m t.threshold (degree D F)
  have h := after s u c
  unfold Surface.total Surface.price Contact.fee
  omega

omit [Fintype V] [DecidableEq K] [Field K] in
theorem idle (s : k ≤ m) (h : H ≤ 2*t.threshold) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) :
    Pass.fee m (Pass.idle t e D F) (Visible.rate D F H) ≤
      4500*work m t.threshold (degree D F) := by
  refine meter (count:=fun _ => 0) s ?_ (by simp)
  intro i u
  rw [Nat.mul_zero,Nat.add_zero]
  exact visible_bound (lt_of_not_ge u.1) s h _

omit [DecidableEq K] [Field K] in
theorem scan (s : k ≤ m) (h : H ≤ 2*t.threshold) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) :
    Visible.scanFee t r e D F H ≤ 4700*work m t.threshold (degree D F) := by
  have q := square m t.threshold (degree D F)
  have p := idle s h e D F
  have l : 7+GridSize m k*(8+GridSize m k*11) ≤ 200*(m+1)^2 := by
    unfold GridSize
    nlinarith [Nat.mul_le_mul_left m s]
  rw [Visible.scanFee,axis_length r e]
  omega

end
end FastLDMI.Tier.Dues
