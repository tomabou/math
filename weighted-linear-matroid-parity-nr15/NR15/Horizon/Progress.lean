import NR15.Horizon.Witness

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
variable {n₁ : ℕ} {v₁ : 0 < δ}
  {z₁' : State F X} {spent₀ : ℝ}
abbrev stamp (x : Desk F X) (a : Tags) (n : ℕ) :=
  pick (key x a n)
def stage (u : Spec) (b c : Board) (D' : Factors F) (t : Tape) (a₁ : Meter) (d : Split)
    (x₀ : X) (a : Tags) (n j : ℕ) (r₀ : Response) (z : Alight.Result) :=
  advance (desk u b c D' t a₁ d x₀,a,j) n (report b c D' a₁ j z r₀ u,next u b a r₀)

theorem Trial.advance (v : Trial g r₁ w₁ p₀ T P i r₀)
    (e : j = stamp (desk u b c D' t a₁ d x₀) a n₁)
    (p₁ : issue sens k v₁ (desk u b c D' t a₁ d x₀,a,j)
        (report b c D' a₁ j z r₀ u,next u b a r₀) (tally u b c a₁ t j D' T τ))
    (q : Report F) :
    step sens k v₁ (status (desk u b c D' t a₁ d x₀) a n₁ q)
      (stage u b c D' t a₁ d x₀ a n₁ j r₀ z) (tally u b c a₁ t j D' T τ) := by
  have y := (invoice_le g.rates (g.actual r₁) b (deck t a₁ j) T).1
  have h : ((↑(tests t+1+1):ℝ)+1) ≤ tally u b c a₁ t j D' T τ := by
    refine le_trans ?_ y
    have l := floor g.rates
    have f := g.count
    have p₂ := g.rates.frame.wide
    exact_mod_cast (by omega : tests t+1+1+1 ≤ 20*baseline u)
  have f : assemble (key (desk u b c D' t a₁ d x₀) a n₁) =
      (desk u b c D' t a₁ d x₀,a,j) := by rw [e];rfl
  refine ⟨rfl,le_trans (le_add_of_nonneg_left (by positivity)) h,h,
    (report b c D' a₁ j z r₀ u,next u b a r₀),?_⟩
  dsimp only [status]
  change j = pick (desk u b c D' t a₁ d x₀,a,n₁) at e
  dsimp only [assemble];rw [← e];exact ⟨p₁,rfl⟩

theorem Trial.stops (v : Trial g r₁ w₁ p₀ T P i r₀) (n : ℕ)
    (y : i = 0 → j = tests t+1) :
    test (stage u b c D' t a₁ d x₀ a n j r₀ z) = false := by
  change (decide (r₀.1.1.2 = 0) && decide (j < tests t+1)) = false
  rw [Bool.eq_false_iff,ne_eq, Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,signal v.1]
  exact fun h => h.2.ne (y h.1)
    
theorem Trial.retry (v : Trial g r₁ w₁ p₀ T P 0 r₀) (n : ℕ)
    (y : j < tests t+1) :
    stage u b c D' t a₁ d x₀ a n j r₀ z = status (desk u b c D' t a₁ d x₀) (next u b a r₀)
      (2*n) (report b c D' a₁ j z r₀ u) := by
  have e : failed (report b c D' a₁ j z r₀ u) (tests t+1) j = true :=
    by simp only [failed,report,Bool.and_eq_true,decide_eq_true_eq,signal v.1,y,and_self]
  exact congrArg (fun x => ((desk u b c D' t a₁ d x₀,next u b a r₀,2*n),x,
    report b c D' a₁ j z r₀ u)) e
end Horizon

end NR15.Gate
