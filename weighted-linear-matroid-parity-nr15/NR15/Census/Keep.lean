import NR15.Census.Room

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
namespace Census
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}

theorem Ready.keep (v : Ready N Q M q r b w d) (h : Firm b D)
    (f : upper b D w) (p : Complete b D q₀) :
    Ready N Q M q r (Gate.keep b q₀.1) q₀.2 d := by
  intro j l
  have a₄ : outputs (Gate.keep b q₀.1) (bar d j) (bar d (j+1)) ⊆
      outputs b (bar d j) (bar d (j+1)) := by
    intro i u₁
    obtain ⟨y,g⟩ := mem_pane.mp u₁
    exact mem_pane.mpr ⟨p.live.mem y,g⟩
  refine ⟨(Nat.mul_le_mul_right _ (card_le_card a₄)).trans (v j l).all,
    (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (v j l).row,
    (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (v j l).col⟩
  · intro i y
    exact mem_dark.mpr ⟨a₄ (mem_dark.mp y).1,(mem_dark.mp y).2⟩
  intro i y
  obtain ⟨e,z⟩ := mem_dark.mp y
  obtain ⟨u₁,t₁,t₂,t₃⟩ := sight.mp e
  rw [h.remaining p.live] at u₁
  have l₁ := (mem_filter.mp u₁).1
  rw [p.tip _ (sites_col l₁)] at t₃
  exact mem_dark.mpr ⟨sight.mpr ⟨l₁,t₁,t₂,t₃.trans_le (f _ (sites_col l₁)).1⟩,z⟩

def newRows (b : Board) (lo : ℕ) := (rows b).filter fun i => lo ≤ i

structure Added (N Q n r : ℕ) (b : Board) : Prop where
  all : (newRows b n).card * Q ≤ r
  row : (dark (newRows b n) (hue b)).card * N ≤ r
  col : (dark (New.arrivals b n) (ink b)).card * N ≤ r

theorem past_card (x₁ : S ⊆ H ∪ R) (x₂ : H.card * Q ≤ M * Q + r)
    (x₃ : R.card * Q ≤ n) :
    S.card * Q ≤ M * Q + (r+n) := by
  refine (Nat.mul_le_mul_right Q ((card_le_card x₁).trans (card_union_le ..))).trans ?_
  rw [add_mul,← add_assoc]
  exact Nat.add_le_add x₂ x₃

end Census
end NR15.Gate
