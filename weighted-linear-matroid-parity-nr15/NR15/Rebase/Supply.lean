import NR15.Rebase.Feed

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
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (Gate.rows b) (cols b) (axis b D)}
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
variable {c₀ : Board} {D₁ : Factors F}

def update (u : Spec) (D D' : Factors F) (φ ψ ξ : ℝ) (n h : ℕ) :=
  price u φ ψ ξ n h + delivery u D D' h

theorem price_le (u : Spec) (φ ψ : ℝ) (e : 0 ≤ ξ) (h : ℕ) (v : n ≤ m) :
    price u φ ψ ξ n h ≤ price u φ ψ ξ m h := by
  unfold price roomCost
  gcongr

theorem Quote.provide (z : Quote u p₁ D' k δ M q K φ ψ ξ)
    (g₁ : Horizon.Frame u b₀ b D₀ D t a₀₀) (g₂ : Census.Measured b₀ b t a₀₀)
    (q₁ : Horizon.Useful u b₀ b D₀ D t a₀₀ P i rep m)
    (v : Stocked u p₁ M q b₀ D₀ a.2 s₁) (y₀ : Archive b₀ D₀ a)
    (h : Moves (Horizon.current b rep) D c D' x y P E B Y) (g : Swapped c E s₀)
    (a₂ : Fit (tall u) (short u) c) (e₂ : (blackSites c).card ≤ short u) (e₃ : P.card ≤ K) :
    let w := ceiling c s₀ rep.2.2.1
    ∃ s T, send k δ (feed u p₁ s₁ b₀ b D c D' w s₀ Y a₀₀ t rep) s T ∧
      Facing u p₁ M q c D' w s ∧
      T + funds u ψ ξ s ≤ funds u ψ ξ s₁ +
        update u D D' φ ψ ξ (Horizon.aim u a₀₀ t i) P.card := by
  dsimp only
  have t₁ := q₁.found.chosen.listed
  have l := loaded h t₁ g q₁.link
  obtain ⟨s,T,v₁,y₁,w₁⟩ := z.proceed v h q₁.target y₀.live y₀.recorded q₁.tips
    (Census.proper g₁ g₂ q₁) g q₁.found.chosen.marked l a₂ e₂ e₃
  let w := ceiling c s₀ rep.2.2.1
  let f := feed u p₁ s₁ b₀ b D c D' w s₀ Y a₀₀ t rep
  have u₁ : due f + 1 ≤ delivery u D D' P.card := by
    have e := q₁.shape.fit.bound
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right g₁.count _)
      (cost_le h t₁ g e a₂.bound e)) _
  have q₂ : (0:ℝ) ≤ T := zero_le_one.trans v₁.1
  refine ⟨s,T + delivery u D D' P.card,⟨(le_trans (by exact_mod_cast u₁ :
    (due f:ℝ)+1 ≤ delivery u D D' P.card) (le_add_of_nonneg_left q₂)), T,?_,
    le_add_of_nonneg_right (by positivity)⟩,y₁,?_⟩
  · rw [t₁.card] at v₁
    exact v₁
  unfold update
  linarith only [w₁,price_le u φ ψ z.unit P.card (Census.enough q₁)]

end Rebase
end NR15.Gate
