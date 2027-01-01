import FastLDMI.Batched.Add
import FastLDMI.MM.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}
open Redo
variable {R : Fin m → W} {Y : Fin k → Term V W K}
variable {M : MM.Mat K m g.len}

structure Fuel (G : MM.Kernels) (K : Type) [Field K] (n β : ℕ) : Prop where
  pos : 1 ≤ β
  thin : ∀ a, 0 < a → a ≤ n → Kernel G.thin K a (Nat.sqrt a) β
  dense : ∀ a, 0 < a → a ≤ n → ∀ k : ℕ, a ≤ k^4 → Kernel G.wide K a a (β*k)

variable {ε S T₀ B F : ℝ} {G : MM.Kernels} {β : ℕ}

theorem quartic (w : a ≤ k^4) : (a:ℝ)^(1/4:ℝ) ≤ k := by
  have p := Real.rpow_le_rpow (x:=(a:ℝ)) (y:=(k:ℝ)^4) (z:=1/4)
    (by positivity) (by exact_mod_cast w) (by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (k:ℝ)),show (↑(4:ℕ):ℝ)*(1/4)=1 by norm_num,
    Real.rpow_one] at p
  exact p

theorem sqrt_dim (a : ℕ) : Nat.sqrt a ≤ ⌈(a:ℝ)^(1/2:ℝ)⌉₊ := by
  rw [← Real.sqrt_eq_rpow]
  have p : (Nat.sqrt a:ℝ)^2 ≤ (a:ℝ) := by exact_mod_cast Nat.sqrt_le' _
  exact Nat.cast_le (α := ℝ) |>.mp ((Real.le_sqrt_of_sq_le p).trans (Nat.le_ceil _))

theorem bound_shape (z : 0 ≤ ε) (s : 0 ≤ S) (a₀ : 0 < a) (a₁ : a ≤ n)
    (p : S * (n:ℝ)^ε ≤ (β:ℝ)) :
    S * (a:ℝ)^(2+ε) ≤ (↑(β*a^2):ℝ) := by
  have d : 0 < (a:ℝ) := by positivity
  rw [Real.rpow_add d,Real.rpow_two]
  have y := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr a₁) z) s
  push_cast
  rw [mul_comm ((a:ℝ)^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (y.trans p) (sq_nonneg _)

theorem bound_thick (z : 0 ≤ ε) (s : 0 ≤ S) (a₀ : 0 < a) (a₁ : a ≤ n)
    (p : S * (n:ℝ)^ε ≤ (β:ℝ)) (t : a ≤ k^4) :
    S * (a:ℝ)^(9/4+ε) ≤ (↑(β*k*a^2):ℝ) := by
  rw [show (9:ℝ)/4+ε = 2+ε+1/4 by ring,Real.rpow_add (by positivity : 0 < (a:ℝ)),← mul_assoc]
  refine le_trans (mul_le_mul (bound_shape z s a₀ a₁ p) (quartic t)
    (by positivity) (by positivity)) ?_
  push_cast
  exact le_of_eq (by ring)


end
end FastLDMI.Batched
