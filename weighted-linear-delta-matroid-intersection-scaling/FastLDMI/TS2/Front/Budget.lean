import FastLDMI.TS2.Front.Table

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

variable {P Q : Picks V K n} {r : Report K m n} {e : Fin m → V}

variable {B ε : ℝ} {M U c : ℕ} {d : Bank}

theorem report_bounded (z : Schur.Performance s (9/4+ε) B) (a : 0 ≤ ε)
    (K : Type) [Field K] (p : 0 < n) (t : 3*n ≤ M) (v : M ≤ U^4)
    (h : TimeSplit.factor B ε M ≤ c) : Fit s K n (9*c*U) := by
  refine ⟨z.good,p,?_⟩
  intro m k
  let l := max m n + 1
  have y : l ≤ 3*n := by unfold l;omega
  have lM : l ≤ M := y.trans t
  have q : (l:ℝ)^(1/4:ℝ) ≤ U := by simpa using TimeSplit.fraction (by decide) (lM.trans v)
  have r : B * (l:ℝ)^ε ≤ c := by
    refine le_trans ?_ ((Nat.le_ceil (B*(M:ℝ)^ε)).trans (Nat.cast_le.mpr h))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr lM) a) z.pos.le
  have j : (0:ℝ) < l := by unfold l;positivity
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine (z.bound K m n).trans ?_
  change B * (l:ℝ)^((9:ℝ)/4+ε) ≤ _
  have m₁ : (l:ℝ) ≤ 3*n := by exact_mod_cast y
  rw [show (9:ℝ)/4+ε = ε+1/4+2 by ring,Real.rpow_add j,Real.rpow_add j,Real.rpow_two,
    ←mul_assoc,←mul_assoc]
  push_cast
  refine le_trans (b:=(c:ℝ)*U*((3*n)^2)) ?_ (by ring_nf;exact le_rfl)
  exact mul_le_mul (mul_le_mul r q (by positivity) (by positivity))
    (pow_le_pow_left₀ j.le m₁ 2) (sq_nonneg _) (by positivity)

theorem bounded_table (g : d.Performance ε B) (a : 0 ≤ ε) (K : Type) [Field K]
    (p : 0 < n) (t : n ≤ M) (v : M ≤ U^4) (h : TimeSplit.fee B ε M ≤ c)
    (y : m ≤ M) (x : l ≤ n) :
    expense d K m n l ≤ (80+3*c*U)*M*n := by
  have r := TimeSplit.wide g a K (p.trans_le t) y t (x.trans t) v
  have q : c*M*((3*n)*U) = 3*c*U*M*n := by ring
  have z : TimeSplit.time d K m n l ≤ 3*c*U*M*n :=
    (r.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ h)
      (Nat.mul_le_mul_right _ (show l+n+1 ≤ 3*n by omega)))).trans q.le
  have w := Nat.le_mul_of_pos_right M p
  have u := Nat.mul_le_mul_right n t
  have o := Nat.mul_le_mul_right n y
  have e := Nat.mul_le_mul_left n x
  unfold expense
  linarith

end Front

end
end FastLDMI.TS2
