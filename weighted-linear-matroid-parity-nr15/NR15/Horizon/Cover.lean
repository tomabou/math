import NR15.Horizon.Paid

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
def current (c : Board) (q : Report F) := keep (crop c q.2.1.1) q.2.1.2
def renew (u : Spec) (q : Report F) (b : Board) (z : Alight.Result) : Tags :=
  (restore u (keep b z.1) q.1.2,z.2)
def route (c : Board) (D : Factors F) (t : Tape) (P : Finset ℕ) (q : Report F)
    (i : ℕ) (c' : Board) (D' : Factors F) (E : Finset ℕ) (B Y : Columns F) :=
  let x := current c q
  Moves x D c' D' (leftOf x D t i) (rightOf x D t i) P E B Y
def expense (u : Spec) (q : Report F) (f₀ : Fees) (c' : Board) (D'' : Factors F)
    (s : Mem Bool) (z : Alight.Result) :=
  Alight.work f₀ c' D'' (ceiling c' s q.2.2.1) (sites c') +
    value u (keep c' z.1) D'' (renew u q c' z).1

def After (u : Spec) (c : Board) (D : Factors F) (t : Tape) (P : Finset ℕ)
    (q : Report F) (i : ℕ) (n : ℕ) :=
  ∀ j, i = j+1 → ∀ c' D' E B Y, route c D t P q j c' D' E B Y →
    ∀ s, Swapped c' E s → ∀ f₀, baseN f₀ = tall u → baseQ f₀ = short u →
      Fit (tall u) (short u) c' → ∀ z, Complete c' D' z →
      Archive (keep c' z.1) D' (renew u q c' z) ∧ expense u q f₀ c' D' s z ≤ n

theorem Trial.success (v : Trial g r₁ w₁ p₀ T P (i+1) r₀) :
    let m := look b c a₁ j z
    let cost := WP.volume T (span u)
    let limit := value u b D a.1 + 3 * credit u a₁ j + (5*P.card+1)*tall u
    After u c D' t P (report b c D' a₁ j z r₀ u) (i+1) (limit - cost) := by
  intro m cost ll
  let u₁ := labels b c a₁ j z a
  have p₂ : Archive m D' u₁ := (g.adds r₁).archive w₁ p₀
  have y := past w₁ (g.adds r₁) (g.actual r₁) p₀ g.rates.frame.short
  have q := g.due r₁
  have h₁ : (P ∩ cols m).card * tall u ≤ P.card * tall u :=
    Nat.mul_le_mul_right _ (card_le_card inter_subset_left)
  intro k e c' D'' E B Y r s a₂ f₀ nx qx fit z' ok
  have me := Nat.succ.inj e;subst k
  obtain ⟨b₁,u₂⟩ := Moves.archive r v ok rfl rfl
  refine ⟨b₁,Nat.le_sub_of_add_le ?_⟩
  have c₀ : Fit (baseN f₀) (baseQ f₀) c' := by rw [nx,qx];exact fit
  have e₁ := Alight.settlement r p₂.live c₀ p₂.recorded a₂ ok
  rw [nx,qx] at e₁
  have e₂ := rebate u₂ g.rates.frame.big
  change value u m D' u₁.1 ≤ _ at y
  dsimp only [ll,cost,expense,value,report,renew,look,current,labels,u₁,m,part] at e₁ e₂ h₁ y q ⊢
  linarith only [e₁,e₂,h₁,y,q,Nat.zero_le (tax u (deck t a₁ j))]
end Horizon

end NR15.Gate
