import NR15.Tenure.Charges

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tune

open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k h m a q n R d D w P s y g u v r b : ℕ} {t : Stage F}

def repeatRoot (k : ℕ) (R : ℕ) := Nat.sqrt^[k] R

theorem root_step (k R : ℕ) : repeatRoot (k+1) R = (repeatRoot k R).sqrt :=
  Function.iterate_succ_apply' .. 

theorem root_le (k R : ℕ) : repeatRoot k R ≤ R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [root_step];exact (Nat.sqrt_le_self _).trans ih

theorem root_bounds (k R : ℕ) :
    (repeatRoot k R)^(2^k) ≤ R ∧ R < (repeatRoot k R+1)^(2^k) := by
  induction k with
  | zero => simp [repeatRoot]
  | succ k ih =>
    rw [root_step,pow_succ,mul_comm (2^k),pow_mul,pow_mul,sq,sq]
    exact ⟨(Nat.pow_le_pow_left (Nat.sqrt_le _) _).trans ih.1,
      ih.2.trans_le (Nat.pow_le_pow_left (Nat.lt_succ_sqrt _) _)⟩

theorem root_upper (k : ℕ) (p : 1 ≤ R) :
    (repeatRoot k R+1)^(2^k) ≤ 2^(2^k)*R := by
  obtain ⟨u,v⟩ := root_bounds k R
  by_cases h : repeatRoot k R = 0
  · rw [h,zero_add,one_pow]
    exact p.trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact (Nat.pow_le_pow_left (show repeatRoot k R+1 ≤ 2*repeatRoot k R by omega) _).trans
    ((mul_pow ..).le.trans (Nat.mul_le_mul_left _ u))

variable {x : I → X} {r₀ : I → ℕ} {T : I → ℝ}

theorem paid_root (p : Paid F x r₀ T) (b : Budget T) (l : ∀ i, (r₀ i:ℝ) ≤ T i) (k : ℕ) :
    Paid F x (fun i => repeatRoot k (r₀ i)) T := by
  induction k with
  | zero => exact p
  | succ k ih =>
    exact (ih.seq (Ordinary.Route.SquareRoot.paid_sqrt F _ b
      (fun i => (Nat.cast_le.mpr (root_le k _)).trans (l i)))).congr (fun i => (root_step ..).symm)


end NR15.Tune
