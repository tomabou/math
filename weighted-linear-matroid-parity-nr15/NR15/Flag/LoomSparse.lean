import NR15.Flag.LoomRun

/-! Restrict the target list to any subsequence. Each new source
change is charged to a disjoint nonempty interval of old positions.
The final target charges the old right boundary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

variable {z : Board F} {f : ℕ → ℕ}
    (small : ∀ i < rows x, f i < rows z)
    (rise : ∀ i j, i < j → j < rows x → f i < f j)
    (same : ∀ i < rows x, (op x t i).1 = (op z k (f i)).1)

include small rise same
theorem locate (v : i ∈ edges x t) :
    ∃ j ∈ edges z k, f i ≤ j ∧ ∀ a < rows x, i < a → j < f a := by
  obtain ⟨m,e⟩ := mem_filter.mp v
  have l := mem_range.mp m
  have q := small i l
  by_cases u : i+1 < rows x
  · have b := e.resolve_left u.ne
    rw [same i l,same _ u] at b
    have r := rise _ _ (lt_add_one i) u
    have h : ∃ j, f i ≤ j ∧ j < f (i+1) ∧ j ∈ edges z k := by
      by_contra! n
      exact b (along r.le (small _ u) n)
    obtain ⟨j,w,g,y⟩ := h
    refine ⟨j,y,w,?_⟩
    intro a p c
    rcases eq_or_lt_of_le (show i+1 ≤ a from c) with d|d
    · rwa [← d]
    exact g.trans (rise _ _ d p)
  exact ⟨rows z-1,mem_filter.mpr ⟨mem_range.mpr (by omega),.inl (by omega)⟩,
    by omega,fun _ _ _ => by omega⟩

theorem sparse : #(edges x t) ≤ #(edges z k) := by
  choose! g h l p using fun i t => (locate small rise same (i:=i) t)
  apply card_le_card_of_injOn g h
  intro i a j b q
  have u := mem_range.mp (mem_filter.mp a).1
  have w := mem_range.mp (mem_filter.mp b).1
  rcases lt_trichotomy i j with d|d|d
  · exact ((p i a _ w d).not_ge ((l j b).trans_eq q.symm)).elim
  · exact d
  exact ((p j b _ u d).not_ge ((l i a).trans_eq q)).elim

end NR15.Flag.Loom
