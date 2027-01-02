import NR15.Panel.Align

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
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}

theorem left_old (l : j < d.1) (y : bar (adjust d n) j ≤ i) (v : i < n) :
    bar d j ≤ i := by
  rw [adjusted _ _ _ l] at y
  omega
theorem right_old (h : Division b d) (l : j < d.1)
    (y : i < bar (adjust d n) (j+1)) (v : i < extent b) :
    i < bar d (j+1) := by
  rcases (show j+1 ≤ d.1 from l).eq_or_lt with r|r
  · rw [r,h.top];exact v
  rw [adjusted _ _ _ r] at y;omega

theorem old_column (r : Adds b₀ D₀ b D) (h : j ∈ cols b) (e : j < extent b₀) :
    j ∈ cols b₀ :=
  col.mpr ⟨r.low _ (Gate.sub _ h) e,r.cut ▸ (col.mp h).2⟩

theorem old_location (h : Division b₀ d) (l : j₀ < d.1) (v : i < n)
    (y : bar (adjust d n) j₀ ≤ i) (z : i < bar (adjust d n) (j₀+1))
    (e : i < extent b₀) : bar d j₀ ≤ i ∧ i < bar d (j₀+1) :=
  ⟨left_old l y v,right_old h l z e⟩

theorem Kept.localAll (v : Kept σ b₀ D₀ d pages) (h : Division b₀ d)
    (r : Adds b₀ D₀ b D) (z : Moves b D c D' x y P E B Y) :
    LocalAll σ c b D (extent b₀) (adjust d (extent c)) pages := by
  intro j₀ l
  change j₀ < d.1 at l
  refine ⟨(v j₀ l).1,?_⟩
  intro j a₄ q₁ i p₁ y₁ t₁
  have h₁ := old_column r (z.tr a₄.1) q₁
  have h₂ := r.low _ (z.mem p₁) (t₁.trans q₁)
  rw [r.values _ h₁ _ h₂]
  exact (v j₀ l).2 _ ⟨h₁,old_location h l (row.mp (Gate.sub _ a₄.1)).1
    a₄.2.1 a₄.2.2 q₁⟩ _ h₂ (left_old l y₁ (row.mp p₁).1) t₁

end Panel
end NR15.Gate
