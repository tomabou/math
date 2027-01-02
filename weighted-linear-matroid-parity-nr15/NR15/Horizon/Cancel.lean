import NR15.Horizon.Replay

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
variable {g : Prepared u b c D D' t a₁ d sens x₀ δ k τ}
  {r₁ : j ≤ tests t + 1} {w₁ : Archive b D a}
  {p₀ : Complete (part b c a₁ j) D' z}
variable {q : Report F} {r : ℝ} {o₁ : Report F}
def pledge (u : Spec) (τ : ℝ) (m : ℕ) := (m:ℝ)*cash u τ
def capital (u : Spec) (τ : ℝ) (b : Board) (D : Factors F) (a : Tags) :=
  pledge u τ (value u b D a.1)
def single (u : Spec) (D : Factors F) (n : ℕ) (τ : ℝ) :=
  pledge u τ (20*baseline u+5*n) + shift u D
def bonus (u : Spec) (P : Finset ℕ) (τ : ℝ) :=
  pledge u τ ((5*P.card+1)*tall u)
def spent (u : Spec) (D : Factors F) (P : Finset ℕ) (τ : ℝ) (j h : ℕ) :=
  h * single u D j τ + bonus u P τ
def aim (u : Spec) (a : Meter) (t : Tape) (i : ℕ) := 1 + 2*quota u a (receipt t i)

theorem single_pos (r : Rates u D δ k τ) (n : ℕ) : 0 ≤ single u D n τ :=
  add_nonneg (mul_nonneg (by positivity) (cash_nonneg u r.frame.one)) (by unfold shift;positivity)

theorem paid_le (y : Rates u D' δ k τ) (v : New.stock u c (extent b)+tax u t ≤ j)
    (p₀ : j ≤ n) (l : m + WP.volume T (span u) ≤ value u b D a.1 + 3*j + i) :
    invoice u b c D' t T τ + pledge u τ m ≤
      capital u τ b D a + single u D' n τ + pledge u τ i := by
  have e : (20*baseline u + 2*New.stock u c (extent b) + 2*tax u t + WP.volume T (span u))+m ≤
      value u b D a.1 + (20*baseline u+5*n) + i := by omega
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr e) (cash_nonneg u y.frame.one)
  rw [Nat.cast_add,Nat.cast_add (m:=_+_) (n:=i),Nat.cast_add (m:=value u b D a.1)] at h
  unfold invoice capital single pledge;linarith only [h]

def tally (u : Spec) (b c : Board) (a₁ : Meter) (t : Tape) (j : ℕ)
    (D' : Factors F) (T : Caps) (τ : ℝ) :=
  invoice u b (part b c a₁ j) D' (deck t a₁ j) T τ

theorem Trial.paid_fail (v : Trial g r₁ w₁ p₀ T P 0 r₀)
    (l : credit u a₁ j ≤ n) :
    Archive b D (next u b a r₀) ∧
    tally u b c a₁ t j D' T τ + capital u τ b D (next u b a r₀) ≤
      capital u τ b D a + single u D' n τ := by
  obtain ⟨y,m⟩ := v.fail
  have s := paid_le (D:=D) (a:=a) (i:=0) g.rates (g.due r₁) l (le_trans m (Nat.le_add_right _ 0))
  rw [show pledge u τ 0 = 0 by simp [pledge],add_zero] at s
  exact ⟨y,s⟩

theorem Trial.paid_end (v : Trial g r₁ w₁ p₀ T P i r₀) (l : credit u a₁ j ≤ n) :
    ∃ m, After u c D' t P (report b c D' a₁ j z r₀ u) i m ∧
    tally u b c a₁ t j D' T τ + pledge u τ m ≤
      capital u τ b D a + single u D' n τ + bonus u P τ := by
  obtain ⟨m,w₂,r⟩ := v.pay
  exact ⟨m,w₂,paid_le (D:=D) (a:=a) g.rates (g.due r₁) l r⟩
end Horizon

end NR15.Gate
