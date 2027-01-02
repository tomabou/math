import NR15.Rebase.Choice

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

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
open Panel
namespace Rebase
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}
variable {h₁ : Horizon.Frame u b c D D' t a₀₀}
variable {z₀ : ℕ × ℕ × ℕ} {d₂ : Split} {ξ χ₀ : ℝ}
variable {p₁ : Style} {s₁ s₂ : Shelf F}

structure Quote (u : Spec) (p : Style) (D : Factors F) (k : ℕ) (δ : ℝ)
    (M q K : ℕ) (φ ψ ξ : ℝ) : Prop extends Rebuild u p D k δ M q φ ξ where
  rows : 0 ≤ ψ
  localFee : low p ≠ true → Prices k δ (tall u) (2*M) (2*q) (cap p) (tile p) K φ ψ

def advance (u : Spec) (r n h : ℕ) := r + n + h*tall u
def price (u : Spec) (φ ψ ξ : ℝ) (n h : ℕ) :=
  (Census.segments u:ℝ) + 1 + basic u φ + h * ψ + roomCost u (n+h*tall u) ξ

theorem move_cost (u : Spec) (r n h : ℕ) (ξ : ℝ) :
    roomCost u (advance u r n h) ξ =
      roomCost u r ξ + roomCost u (n+h*tall u) ξ := by
  unfold roomCost advance
  push_cast;ring

theorem funded_reset (v : Quote u p₁ D k δ M q K φ ψ ξ)
    (s : Shelf F) (n h : ℕ) :
    basic u φ + roomCost u (advance u (counter s) n h) ξ ≤
      funds u ψ ξ s + price u φ ψ ξ n h := by
  have e : 0 ≤ deposit ψ (cuts s) s.2 :=
    sum_nonneg fun _ _ => mul_nonneg (by positivity) v.rows
  have t₀ : 0 ≤ (h:ℝ)*ψ := mul_nonneg (by positivity) v.rows
  rw [move_cost,price]
  change _ ≤ deposit ψ (cuts s) s.2 + roomCost u (counter s) ξ + _
  linarith only [e,t₀,Nat.cast_nonneg (α:=ℝ) (Census.segments u)]

theorem funded_append (s : Shelf F) (v : (cuts s).1 = Census.segments u)
    (e : d.1 = (cuts s).1) (n h : ℕ)
    (t₀ : τ + deposit ψ d pages ≤ 1 + d.1*φ + h * ψ + deposit ψ d s.2)
    (ξ : ℝ) :
    ((cuts s).1 + 1 + τ) + funds u ψ ξ (shelf (advance u (counter s) n h) d pages) ≤
      funds u ψ ξ s + price u φ ψ ξ n h := by
  change ((cuts s).1 + 1 + τ) +
    (deposit ψ d pages + roomCost u (advance u (counter s) n h) ξ) ≤
    deposit ψ (cuts s) s.2 + roomCost u (counter s) ξ + _
  have q₁ : deposit ψ d s.2 = deposit ψ (cuts s) s.2 := by rw [deposit,deposit,e]
  rw [move_cost,price,basic]
  rw [q₁,e,v] at t₀
  rw [v]
  linarith only [t₀]

end Rebase
end NR15.Gate
