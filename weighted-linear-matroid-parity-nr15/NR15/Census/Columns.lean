import NR15.Census.Keep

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

namespace Stretch
variable (h : Division b₀ d) (hl : j₀ < d.1) (add : Adds b₀ D₀ b D)
  (mv : Moves b D c D' x y P E B Y)
include h hl add mv
local notation "lo₀" => bar d j₀
local notation "hi₀" => bar d (j₀+1)
local notation "lo₁" => bar (adjust d (extent c)) j₀
local notation "hi₁" => bar (adjust d (extent c)) (j₀+1)

theorem column (y₀ : Legal b₀ D₀) (t₀ : Tips b₀ D₀ w₀₀)
    (q₁ : Tips b D w) (g : Swapped c E s₀)
    (z : i ∈ black c (ceiling c s₀ w) lo₁ hi₁) (u₁ : i ∉ E) :
    chief b i ∈ black b₀ w₀₀ lo₀ hi₀ ∪ dark (New.arrivals b (extent b₀)) (ink b) := by
  obtain ⟨e,r₁⟩ := mem_dark.mp z
  obtain ⟨e₁,_,e₃,e₄⟩ := sight.mp e
  have c₁ := sites_col e₁
  have c₂ := mv.tr c₁
  have j₁ := chief_mem c₂
  have j₂ := sites_col j₁
  have j₃ := add.live.firm.copies j₂ c₂ (chief_family c₂)
  have j₄ : ink b (chief b i) = true :=
    j₃.1.trans ((mv.input _ c₁ u₁).symm.trans r₁)
  by_cases u : chief b i < extent b₀
  · have v := old_column add j₂ u
    have r₂ := (origin b).low _ c₂
    rw [ceiling,tab_in _ _ (in_sites e₁),ite_eq_right (mt (g _ c₁).mp u₁),
      q₁ _ c₂,← j₃.2] at e₄
    have z₁ := lt_of_lt_of_le e₄ (min_le_right ..)
    have z₂ := (tip_le b D (chief b i))
    have z₃ := r₂.trans_lt (in_sites e₁)
    have z₄ := old_location h hl z₃ (e₄.le.trans ((min_le_right ..).trans z₂))
      (r₂.trans_lt e₃) u
    have v₁ := (add.old_site v).mp j₁
    have v₂ : lo₀ < w₀₀ (chief b i) := by
      rw [add.previous_tips y₀ t₀ v]
      rw [adjusted _ _ _ hl] at z₁
      omega
    exact mem_union_left _ (mem_dark.mpr ⟨sight.mpr ⟨v₁,z₄.1,z₄.2,v₂⟩,
      (add.input _ v).symm.trans j₄⟩)
  exact mem_union_right _ (mem_dark.mpr ⟨mem_filter.mpr ⟨j₁,le_of_not_gt u⟩,j₄⟩)

theorem row (z : i ∈ outputs c lo₁ hi₁) :
    (i ∈ outputs b₀ lo₀ hi₀ ∧ hue c i = hue b₀ i) ∨
    (i ∈ newRows b (extent b₀) ∧ hue c i = hue b i) := by
  obtain ⟨a,b₁,c₁⟩ := mem_pane.mp z
  have t₁ := mv.mem a
  by_cases y : i < extent b₀
  · have t₂ := add.low _ t₁ y
    exact .inl ⟨mem_pane.mpr ⟨t₂,old_location h hl (Gate.row.mp a).1 b₁ c₁ y⟩,
      (mv.output _ a).trans (add.output _ t₂)⟩
  exact .inr ⟨mem_filter.mpr ⟨t₁,le_of_not_gt y⟩,mv.output _ a⟩

end Stretch

end Census
end NR15.Gate
