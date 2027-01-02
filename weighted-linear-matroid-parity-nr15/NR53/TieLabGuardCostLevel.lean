import NR53.TieLabGuardCredit

/-! The bit-width factor for sparse reads is paid once per query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.Guard
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract Renew Restitch Repair.Actual
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
  {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
  {c : Fin a.1.2 → ℤ} {n N j : ℕ} {issuer : Phys.Uncut.Issuer F}
  {solver : Sparse.Input F → Sparse.Stage F}
  {b f : NR53.Counts} {z : Slim.Start F}
variable {x y₀ : Cell F}
  {B : ℕ} {A₀ : Mat F a.1.1 a.1.2}
  {q : Call F} {E : ℕ}
open Period.Stock

def basic (δ : ℝ) (u N i : ℕ) := (i:ℝ)*Interval.rate δ u N
def rate (δ : ℝ) (u N E i : ℕ) := basic δ u N i * (logFactor N:ℝ)^(E+1)
def bill (δ : ℝ) (u N E i : ℕ) := 1 + rate δ u N E i

theorem basic_pos {i : ℕ} : 0 ≤ basic δ u N i := by
  unfold basic Interval.rate Route.multiplier
  positivity

theorem rate_pos {i : ℕ} : 0 ≤ rate δ u N E i :=
  mul_nonneg basic_pos (by positivity)

theorem one {i : ℕ} : 1 ≤ bill δ u N E i := le_add_of_nonneg_right rate_pos

theorem on_log {i : ℕ} : basic δ u N i * logFactor N ≤ bill δ u N E i := by
  have a : (1:ℝ) ≤ (logFactor N:ℝ)^E :=
    one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [rate,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right basic_pos a) (by positivity)

theorem at_least {i : ℕ} : basic δ u N i ≤ bill δ u N E i :=
  (le_mul_of_one_le_right basic_pos (Nat.one_le_cast.mpr (logFactor_pos N))).trans on_log

theorem billing {i : ℕ} {t : ℝ} (a : t ≤ 499*basic δ u N i)
    (_p : 0 ≤ t) (l : j ≤ 17*logFactor N) :
    t*(1+j) ≤ 8982*bill δ u N E i := by
  have g : 1+j ≤ 18*logFactor N := by have := logFactor_pos N; omega
  have k : 1+(j:ℝ) ≤ 18*logFactor N := by exact_mod_cast g
  have v := mul_le_mul a k (by positivity) (mul_nonneg (by norm_num) basic_pos)
  linarith only [v,on_log (δ:=δ) (u:=u) (N:=N) (E:=E) (i:=i)]

/-! The regular page price uses exponent fifteen, including in the low band. -/
theorem enough_units (l : 0 < a.2.1.1) (p : x.1 = true) :
    a.2.1.1^15 ≤ units a x y₀ := by
  rw [units,ite_eq_left p]
  split
  · exact Nat.pow_le_pow_right l (by decide)
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem basic_mono {m : ℕ} (l : n ≤ m) : basic δ u N n ≤ basic δ u N m :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l)
    (by unfold Interval.rate Route.multiplier; positivity)

theorem enough_page {m : ℕ} (l : 0 < u) (e : u^15 ≤ m) :
    Rounds.trimmedPage δ (u^12) N ≤ basic δ u N m := by
  refine (Rounds.trimmed_plain _ _ _).trans ?_
  rw [Rescan.page_eq l]
  exact basic_mono e

theorem enough_memory {m : ℕ} (l : 0 < u) (p : 0 ≤ δ) (e : u^15 ≤ m) :
    Feed.memory u N ≤ 499*basic δ u N m := by
  have f : u^12 ≤ m := (Nat.pow_le_pow_right l (by decide : 12 ≤ 15)).trans e
  have g := mul_le_mul_of_nonneg_left (Meter.rate_basic (N:=N) l p)
    (by positivity : 0 ≤ (u:ℝ)^12)
  unfold Feed.memory
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (basic_mono (δ:=δ) (N:=N) f) (by norm_num : (0:ℝ) ≤ 499))
  unfold basic
  rw [Nat.cast_pow]
  linarith only [g]

theorem enough_N {m : ℕ} (l : 0 < u) (p : 0 ≤ δ) (e : u^15 ≤ m) :
    (N:ℝ) ≤ basic δ u N m := by
  have f := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N)
    (one_le_pow₀ (n:=2) (Nat.one_le_cast (α:=ℝ) |>.mpr (logFactor_pos N)))
  exact (f.trans (Meter.rate_basic l p)).trans
    (le_mul_of_one_le_left (by unfold Interval.rate Route.multiplier;positivity)
      (Nat.one_le_cast.mpr ((pow_pos l 15).trans_le e)))

end NR53.Branched.Rescan.Outer.Guard
