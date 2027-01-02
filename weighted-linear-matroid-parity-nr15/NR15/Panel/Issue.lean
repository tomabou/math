import NR15.Panel.Earn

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
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}

def Local (c : Board) (b : Board) (D : Factors F) (n lo hi : ℕ) (a : Page F) :=
  ∀ j, member c lo hi j → j < n → ∀ i ∈ rows c, lo ≤ i → i < j →
      cell a j i = axis b D j i

def issued (k : ℕ) (δ : ℝ) (v : Portion F) (σ : ℕ) (φ ψ : ℝ) (p : ℕ)
    (c : Board) (D' : Factors F) (lo hi : ℕ) (a : Page F) (T : ℝ) :=
  1 ≤ T ∧ renew k δ v a T ∧ Good σ a ∧ Honest c D' lo hi (cell a) ∧
    T + len a * ψ = φ + (len v.1.2 + (p:ℝ))*ψ

theorem issue (p : Prices k δ N M q σ m K φ ψ)
    (h : Moves b D c D' x y P E B Y)
    (z : ∀ i, mask i = true ↔ i ∈ P) (g : Swapped c E s₀)
    (d₀ : Loaded b D c D' n P E Y payload)
    (a₄ : Local c b D n lo hi a₁) (f₁ : Good σ a₁)
    (e : Within M q c w lo hi) (h₁ : upper c D' w)
    (f : extent c ≤ N) (l : hi ≤ extent c) (k₁ : P.card ≤ K) :
    ∃ a T, issued k δ (applyOne σ m c w lo hi a₁ (tools n mask s₀ payload))
      σ φ ψ (pane P lo hi).card c D' lo hi a T := by
  have r := pivot_list z lo hi
  have e₁ : (pivot mask lo hi).1 ≤ K :=
    r.card.symm.le.trans ((card_le_card (filter_subset ..)).trans k₁)
  have e₂ : (pivot mask lo hi).1 ≤ N := by
    have t₀ : pane P lo hi ⊆ range hi := fun _ i => mem_range.mpr (mem_pane.mp i).2.2
    exact r.card.symm.le.trans ((card_le_card t₀).trans ((card_range _).le.trans (l.trans f)))
  let v := applyOne σ m c w lo hi a₁ (tools n mask s₀ payload)
  let u := append (args v)
  have v₁ : Honest c D' lo hi (cell u) :=
    Action.combines h f₁.1 a₄ g r d₀.changed d₀.new d₀.left d₀.right
  obtain ⟨y₁,y₂,y₃⟩ := cooled σ m h.firm h₁ v₁
    (skip_bound _ _ _ _ _ _ f₁.1)
  refine ⟨drained (cool σ m c w lo hi u),charge φ ψ σ (len u),
    le_trans (by linarith [(Nat.cast_nonneg (α:=ℝ) N)]) (p.floor _),
    pricing p e f l f₁ e₁ e₂,y₁,y₂,?_⟩
  rw [y₃,payment,r.card]
  change φ + ((len a₁ + (pivot mask lo hi).1 : ℕ):ℝ)*ψ = _
  rw [Nat.cast_add]; rfl

end Panel
end NR15.Gate
