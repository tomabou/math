import NR15.Rebase.Money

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

theorem Quote.proceed (z : Quote u p₁ D' k δ M q K φ ψ ξ)
    (v : Stocked u p₁ M q b₀ D₀ w₀₀ s₁)
    (h : Moves b D c D' x y P E B Y)
    (a₁ : Adds b₀ D₀ b D) (l : Legal b₀ D₀) (t₀ : Tips b₀ D₀ w₀₀) (v₀ : Tips b D w)
    (e₁ : Census.Added (tall u) (short u) (extent b₀) n b)
    (g : Swapped c E s₀) (f : ∀ i, mask i = true ↔ i ∈ P)
    (z₁ : Loaded b D c D' (extent b₀) P E Y payload)
    (a₂ : Fit (tall u) (short u) c) (e₂ : (blackSites c).card ≤ short u) (e₃ : P.card ≤ K) :
    let x := command u p₁ c D' (ceiling c s₀ w) (advance u (counter s₁) n P.card)
      s₁ (tools (extent b₀) mask s₀ payload)
    ∃ s T, serve k δ x s T ∧ Facing u p₁ M q c D' (ceiling c s₀ w) s ∧
      T + funds u ψ ξ s ≤ funds u ψ ξ s₁ + price u φ ψ ξ n P.card := by
  let r := advance u (counter s₁) n P.card
  have g₁ := h.upper_bound a₁.live v₀ g
  dsimp only
  by_cases x₀ : trigger u p₁ r = true
  · have w₁ (a : low p₁ ≠ true) : tall u*short u ≤ scale u*r := by
      have l₁ := (Bool.or_eq_true_iff.mp x₀).resolve_left a
      exact le_of_lt (of_decide_eq_true l₁)
    obtain ⟨s,o,b₁,b₂⟩ := z.paid a₂ e₂ h.firm g₁ w₁ ψ
    refine ⟨s,_,⟨le_trans (le_add_of_nonneg_left (by positivity)) o.1,?_⟩,b₁,?_⟩
    · change (if trigger u p₁ r then _ else _)
      rw [ite_eq_left x₀];exact o
    rw [b₂,add_zero];exact funded_reset z _ _ _
  have a : low p₁ ≠ true := fun q => x₀ (Bool.or_eq_true_iff.mpr (.inl q))
  have r₁ : scale u*r ≤ tall u*short u := le_of_not_gt fun y =>
    x₀ (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true y)))
  have r₂ := v.ready.advance v.cut a₁ h l t₀ v₀ g e₁
  have t₁ := v.exact.localAll v.cut a₁ h
  have t₂ := preserves v.cut (show 0 < (cuts s₁).1 by rw [v.amount];unfold Census.segments;omega)
    (h.cut.trans a₁.cut) a₂.sub
  obtain ⟨a,T,q₁,w₁,p₀⟩ := paid_blocks (z.localFee a) h f g z₁ t₁ t₂
    (r₂.sliced z.size r₁) g₁ a₂.bound e₃
  let d := adjust (cuts s₁) (extent c)
  have e : 0 ≤ T := zero_le_one.trans q₁.1
  have l₁ : 1 ≤ ((cuts s₁).1:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  refine ⟨shelf r d a,((cuts s₁).1:ℝ)+1+T,⟨l₁.trans (le_add_of_nonneg_right e),?_⟩,
    ⟨⟨t₂,v.amount,r₂⟩,w₁⟩,funded_append s₁ v.amount (d:=d) rfl n P.card p₀ ξ⟩
  change (if trigger u p₁ r then _ else _)
  rw [ite_eq_right x₀]
  exact ⟨le_add_of_nonneg_right e,a,T,q₁,le_add_of_nonneg_left (zero_le_one.trans l₁),rfl⟩

end Rebase
end NR15.Gate
