import NR15.Rebase.Spread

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

/-- Low-G mode refreshes every block, high-G mode appends or rebuilds. -/
abbrev Style := (Bool × Limits) × Shape
def style (low : Bool) (σ m : ℕ) (shape : Shape) : Style := ((low,σ,m),shape)
def low (p : Style) := p.1.1
def cap (p : Style) := p.1.2.1
def tile (p : Style) := p.1.2.2

abbrev Shelf (F : Type) := (ℕ × Split) × Mem (Page F)
def shelf (r : ℕ) (d : Split) (pages : Mem (Page F)) : Shelf F := ((r,d),pages)
def counter (s : Shelf F) := s.1.1
def cuts (s : Shelf F) := s.1.2
def probe (p : Style) (b : Board) (s : Shelf F) := glass (cap p) b (cuts s) s.2
def funds (u : Spec) (ψ ξ : ℝ) (s : Shelf F) :=
  deposit ψ (cuts s) s.2 + (scale u * (counter s:ℝ)) * ξ

structure Sound (u : Spec) (M q : ℕ) (b : Board) (w : Mem ℕ) (s : Shelf F) : Prop where
  cut : Division b (cuts s)
  amount : (cuts s).1 = Census.segments u
  ready : Census.Ready (tall u) (short u) M q (counter s) b w (cuts s)

structure Stocked (u : Spec) (p : Style) (M q : ℕ) (b : Board) (D : Factors F)
    (w : Mem ℕ) (s : Shelf F) : Prop extends Sound u M q b w s where
  exact : Kept (cap p) b D (cuts s) s.2

structure Facing (u : Spec) (p : Style) (M q : ℕ) (b : Board) (D : Factors F)
    (w : Mem ℕ) (s : Shelf F) : Prop extends Sound u M q b w s where
  seen : SeenAll (cap p) b D (cuts s) s.2

variable {p₁ : Style} {s₁ : Shelf F}

theorem rebalance (v : Census.Size (tall u) (short u) M q (scale u))
    (h : Fit (tall u) (short u) b) (g : (blackSites b).card ≤ short u)
    (w : Mem ℕ) (pages : Mem (Page F)) :
    Sound u M q b w (shelf 0 (Census.balanced u b) pages) :=
  ⟨Census.divides h g v.pos,rfl,Census.restart (Census.sliced v w b) _ _⟩

theorem Facing.trim (z : Facing u p₁ M q b D w s₁) (h : Firm b D)
    (g : upper b D w) (r : Complete b D q₀) :
    Stocked u p₁ M q (keep b q₀.1) D q₀.2 s₁ :=
  ⟨⟨⟨z.cut.bottom,z.cut.top,z.cut.step⟩,z.amount,z.ready.keep h g r⟩,z.seen.trim r.live⟩

theorem Facing.strip (z : Facing u p₁ M q b D w s₁) :
    Strip b D (cuts s₁) ((sensor F).value (probe p₁ b s₁)) := by
  intro j l i t₁ k g r m
  obtain ⟨v,q₁,q₂⟩ := mem_pane.mp t₁
  have h : chosenPage (probe p₁ b s₁) i = s₁.2 j := by
    dsimp only [chosenPage,probe,glass]
    rw [tab_in _ _ (in_sites v),block_eq z.cut l q₁ q₂,clip,min_eq_left (z.seen j l).1.2]
    rfl
  change cell (chosenPage (probe p₁ b s₁) i) i k = _
  rw [h]
  exact (z.seen j l).2 _ ⟨sites_col v,q₁,q₂⟩ _ g r m

theorem funds_nonneg (u : Spec) (s : Shelf F) (f : 0 ≤ ψ) (g : 0 ≤ ξ) :
    0 ≤ funds u ψ ξ s := add_nonneg (sum_nonneg fun _ _ => mul_nonneg (by positivity) f)
      (by positivity)

end Rebase
end NR15.Gate
