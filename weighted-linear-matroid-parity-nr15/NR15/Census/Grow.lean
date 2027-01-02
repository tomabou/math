import NR15.Census.Columns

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
variable {d₁ : Split} {w₀₀ : Mem ℕ}

theorem Ready.advance (v : Ready N Q M q r b₀ w₀₀ d) (l₁ : Division b₀ d)
    (add : Adds b₀ D₀ b D) (mv : Moves b D c D' x y P E B Y)
    (y₀ : Legal b₀ D₀) (t₀ : Tips b₀ D₀ w₀₀)
    (q₁ : Tips b D w) (g : Swapped c E s₀)
    (g₁ : Added N Q (extent b₀) n b) :
    Ready N Q M q (r+n+P.card*N) c (ceiling c s₀ w) (adjust d (extent c)) := by
  intro j l
  change j < d.1 at l
  have z := v j l
  refine ⟨?_,?_,?_⟩
  · refine le_trans (past_card ?_ z.all g₁.all) (by omega)
    intro i r
    exact mem_union.mpr ((Stretch.row l₁ l add mv r).imp And.left And.left)
  · refine le_trans (past_card ?_ z.row g₁.row) (by omega)
    intro i r
    obtain ⟨r,e⟩ := mem_dark.mp r
    rcases Stretch.row l₁ l add mv r with ⟨a,o⟩|⟨a,o⟩
    · exact mem_union_left _ (mem_dark.mpr ⟨a,o.symm.trans e⟩)
    exact mem_union_right _ (mem_dark.mpr ⟨a,o.symm.trans e⟩)
  let A := black c (ceiling c s₀ w) (bar (adjust d (extent c)) j)
    (bar (adjust d (extent c)) (j+1))
  have y : A ⊆ sites c := fun _ u₁ => (sight.mp (mem_dark.mp u₁).1).1
  have h : (A ∩ E).card ≤ P.card :=
    (card_le_card (inter_subset_inter y (Subset.refl E))).trans
      (mv.switched_count.trans (card_le_card inter_subset_left))
  have u : ((A \ E).image (chief b)).card * N ≤ q*N+(r+n) := by
    apply past_card _ z.col g₁.col
    intro i e
    obtain ⟨i,p,rfl⟩ := mem_image.mp e
    exact Stretch.column l₁ l add mv y₀ t₀ q₁ g (mem_sdiff.mp p).1 (mem_sdiff.mp p).2
  rw [card_image_of_injOn (mv.injection.mono (fun i m => y (mem_sdiff.mp m).1))] at u
  change A.card*N ≤ _
  rw [← card_sdiff_add_card_inter A E,add_mul]
  have h' := Nat.mul_le_mul_right N h
  omega

end Census
end NR15.Gate
