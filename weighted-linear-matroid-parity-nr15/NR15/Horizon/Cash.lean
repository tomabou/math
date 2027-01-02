import NR15.Horizon.Decide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon
def cash (u : Spec) (τ : ℝ) := 1000000000000 * (↑(2*height u+5):ℝ) * τ
def baseline (u : Spec) := WP.Wire.Expense.base (tall u) (chunk u) (scale u)
def shift (u : Spec) (D : Factors F) := (tall u:ℝ) * width D

theorem cash_le (u : Spec) (e : 1 ≤ τ) : 1000000000000 * τ ≤ cash u τ := by
  rw [cash]
  have y : (1:ℝ) ≤ (↑(2*height u+5):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*height u+5)
  exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans e)

theorem cash_one (u : Spec) (e : 1 ≤ τ) : 1 ≤ cash u τ :=
  le_trans (by linarith) (cash_le u e)

theorem cash_nonneg (u : Spec) (e : 1 ≤ τ) : 0 ≤ cash u τ :=
  zero_le_one.trans (cash_one u e)

theorem basal (r : Rates u D δ k τ) : bulk u ≤ baseline u :=
  le_trans (Nat.le_mul_of_pos_right (bulk u) r.frame.scale)
    (Nat.le_mul_of_pos_right _ r.frame.scale)

theorem floor (r : Rates u D δ k τ) : tall u ≤ baseline u :=
  r.frame.batch_le.trans (basal r)

theorem search_le (r : Rates u D δ k τ) (t : Tape) (T : Caps) :
    Gather.cost u D T t τ ≤
    ((2*baseline u+WP.volume T (span u)+tax u t:ℕ):ℝ) * cash u τ + shift u D := by
  have h₀ := cash_le u r.frame.one
  have h₁ : 100000000000*τ ≤ cash u τ := by linarith [r.frame.one]
  have h₂ : 256*τ ≤ cash u τ := by linarith [r.frame.one]
  have h₃ := (Nat.cast_le (α:=ℝ)).mpr (basal r)
  change 100000000000 * ((baseline u + WP.volume T (span u):ℕ):ℝ) * τ + shift u D +
    256*((bulk u:ℝ) + tax u t)*τ ≤ _
  push_cast
  have y₀ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (baseline u:ℝ)+WP.volume T (span u) by positivity)
  have y₁ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ (bulk u:ℝ)+tax u t by positivity)
  linarith [mul_le_mul_of_nonneg_right h₃ (cash_nonneg u r.frame.one)]

theorem fresh_le (y : New.Accurate u b D) (r : Rates u D δ k τ) (n : ℕ) :
    New.toll u b D n τ ≤ ((baseline u+New.stock u b n:ℕ):ℝ)*cash u τ := by
  let m := bulk u + New.stock u b n
  let w₁ := Alight.effort (New.billOf u) b (scope b n (extent b))
    (Alight.total (New.billOf u) b D (New.left b) n (extent b))
  have e : (w₁:ℝ) ≤ 8*m := by exact_mod_cast y.effort_le r n
  have t₁ : (1:ℝ) ≤ m := by
    exact_mod_cast (le_trans (show 1 ≤ bulk u from r.frame.batch_pos) (Nat.le_add_right ..))
  have s : (1:ℝ) ≤ (↑(2*height u+5):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*height u+5)
  have p₂ := zero_le_one.trans r.frame.one
  have v : (bulk u:ℝ) + WP.volume (New.places b n) (span u) ≤ m := by
    exact_mod_cast Nat.add_le_add_left (New.amount_le b n u) (bulk u)
  refine le_trans (b:=(m:ℝ)*cash u τ) ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.add_le_add_right (basal r) _)) (cash_nonneg u r.frame.one))
  change 256*((bulk u:ℝ)+WP.volume (New.places b n) (span u))*τ +
    ((↑(2*height u+5):ℝ)*(100*w₁*(32*τ))+1) ≤ _
  have t₂ : 1 ≤ (m:ℝ)*τ := one_le_mul_of_one_le_of_one_le t₁ r.frame.one
  have t₃ := le_mul_of_one_le_right (show (0:ℝ) ≤ m*τ by positivity) s
  have t₄ := mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ (↑(2*height u+5):ℝ)*τ by positivity)
  unfold cash
  linarith only [t₂,t₃,t₄,mul_le_mul_of_nonneg_right v p₂]
end Horizon

end NR15.Gate
