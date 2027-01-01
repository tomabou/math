import FastLDMI.Tier.Dues.Scalar

/-! # The rates of the marked passes and the clipped odd tests -/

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


section
omit [Fintype V] [Field K] [DecidableEq V]

theorem local_bound (s : p < a) (v : k ≤ m) :
    Small.localFee m (k+k) p ≤ 960*m+320+93*a^2 := by
  unfold Small.localFee
  nlinarith

theorem busy_bound (s : p < a) (v : k ≤ m) {x y : ℕ} (d : x ≤ y) (b : ℕ) :
    6+(Small.localFee m (k+k) p + 80*(m+(k+k)+1)*(x+1)) ≤
      2000*slot m a b + 240*(m+1)*y := by
  have z : 80*(m+(k+k)+1)*(x+1) ≤ 240*(m+1)*(y+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have w := local_bound s v
  rw [Nat.mul_add _ y _,mul_one] at z
  unfold slot
  omega

theorem visible_bound (s : p < a) (v : k ≤ m) (h : H ≤ 2*a) (b : ℕ) :
    41+GridSize m k*74 + Small.quietFee m (k+k) p 100 (b+H) ≤ 2000*slot m a b := by
  have z : p*(14+(b+H)*73) ≤ a*(14+(b+2*a)*73) := Nat.mul_le_mul s.le (by omega)
  have w := local_bound s v
  unfold GridSize Small.quietFee slot
  nlinarith

theorem full_bound (m a b : ℕ) {x y : ℕ} (d : x ≤ y) :
    Surface.localFee m a + 80*(m+1)*x ≤ 2000*slot m a b + 240*(m+1)*y := by
  exact Nat.add_le_add (by unfold Surface.localFee slot; omega) (Nat.mul_le_mul (by omega) d)

end

theorem pull_card (e : V ≃ Fin m) (D : Finset (Fin m)) :
    (pull e D).card = D.card := by
  have y : (pull e D).image e = D := by
    ext i
    simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [← card_image_of_injective _ e.injective,y]

theorem allowance (z : Route.Locus t F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (h : D.card ≤ b) :
    Track.allowance z (pull e D) ≤ 10*slot m t.threshold b := by
  have u : Fintype.card V = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  rw [Track.allowance,pull_card,u,mul_comm D.card]
  unfold slot
  have := Nat.mul_le_mul_left t.threshold h
  omega

end
end FastLDMI.Tier.Dues
