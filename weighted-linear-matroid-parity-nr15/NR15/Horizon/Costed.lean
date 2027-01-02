import NR15.Horizon.Progress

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
def Costed (u : Spec) (b c : Board) (D D' : Factors F) (t : Tape)
    (a₁ : Meter) (d : Split) (sens : Sensor F X) (x₀ : X) (k : ℕ) (slack : 0 < δ)
    (a : Tags) (q : Report F) (n h : ℕ) (τ : ℝ) :=
  ∃ P i m, ∃ y : State F X, ∃ r l,
    Walk (step sens k slack) (status (desk u b c D' t a₁ d x₀) a n q) y r l ∧
    test y = false ∧ l ≤ h+1 ∧ Useful u b c D D' t a₁ P i y.2.2 m ∧
    r + pledge u τ m ≤ capital u τ b D a + spent u D' P τ (aim u a₁ t i) (h+1)

theorem stopCost (p : Trial g r₁ w₁ p₀ T P i r₀)
    (e : j = stamp (desk u b c D' t a₁ d x₀) a n₁)
    (p₁ : issue sens k v₁ (desk u b c D' t a₁ d x₀,a,j)
        (report b c D' a₁ j z r₀ u,next u b a r₀) (tally u b c a₁ t j D' T τ))
    (q : Report F) (l : Fine u b c D' t a₁ n₁) (h : ℕ) (stop : i = 0 → j = tests t+1) :
    Costed u b c D D' t a₁ d sens x₀ k v₁ a q n₁ h τ := by
  obtain ⟨m,s,y⟩ := p.completes e stop l
  refine ⟨P,i,m,_,_,1,Walk.one (p.advance e p₁ q),p.stops _ stop,by omega,s,?_⟩
  have k₀ : (1:ℝ) ≤ (↑(h+1):ℝ) := by exact_mod_cast (by omega : 1 ≤ h+1)
  have g₁ := le_mul_of_one_le_left (single_pos g.rates (aim u a₁ t i)) k₀
  unfold spent;linarith only [y,g₁]

theorem stepCost (p : Trial g r₁ w₁ p₀ T P 0 r₀)
    (e : j = stamp (desk u b c D' t a₁ d x₀) a n₁)
    (p₁ : issue sens k v₁ (desk u b c D' t a₁ d x₀,a,j)
        (report b c D' a₁ j z r₀ u,next u b a r₀) (tally u b c a₁ t j D' T τ))
    (q : Report F) (l : Fine u b c D' t a₁ n₁) {h : ℕ} (lt : j < tests t+1)
    (tail : Costed u b c D D' t a₁ d sens x₀ k v₁ (next u b a r₀)
      (report b c D' a₁ j z r₀ u) (2*n₁) h τ) :
    Costed u b c D D' t a₁ d sens x₀ k v₁ a q n₁ (h+1) τ := by
  obtain ⟨R,i,m,x,r,v,s,f₁,g₁,w₂,y⟩ := tail
  have u₁ := p.advance e p₁ q
  rw [p.retry _ lt] at u₁
  refine ⟨R,i,m,x,_,_,Walk.cons u₁ s,f₁,by omega,w₂,?_⟩
  have h₀ : credit u a₁ j ≤ aim u a₁ t i := by
    rw [e];exact (scored (key (desk u b c D' t a₁ d x₀) a n₁)).trans (l _ _ _ _ _ w₂.found)
  have y₁ := (p.paid_fail h₀).2
  unfold spent at y ⊢
  rw [Nat.cast_add (h+1) 1,Nat.cast_one]
  linarith only [y,y₁]
end Horizon

end NR15.Gate
