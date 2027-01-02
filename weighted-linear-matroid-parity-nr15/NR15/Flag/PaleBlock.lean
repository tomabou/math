import NR15.Flag.PaleRank

/-! Stable concatenation of trial blocks. Only the local upper
implication needs the order on old arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 Finset Submodule
open scoped Classical
variable {F V I E J X : Type} [Field F] [AddCommGroup V] [Module F V]
    {v : X → V} {rank : J → ℕ} {pick : J → I} {block : J → E}
    {eval : E → I → X} {key : E → ℕ} {score : I → ℕ}
    {ord : X → X → Prop} {L : V →ₗ[F] V}

def src (eval : E → I → X) (block : J → E) (pick : J → I) (j : J) :=
  eval (block j) (pick j)

local notation "c" => src eval block pick
local notation "rows" => v ∘ src eval block pick

structure Blocks (F : Type) [Field F] [Module F V]
    (v : X → V) (eval : E → I → X) (key : E → ℕ) (score : I → ℕ)
    (block : J → E) (pick : J → I) (rank : J → ℕ) : Prop where
  sorting : Function.Injective rank
  above : ∀ j k, key (block j) < key (block k) → rank j < rank k
  localFull : ∀ e i, v (eval e i) ∈
    span F ((v ∘ src eval block pick) '' {k | block k = e})
  localUpper : ∀ j i, score (pick j) < score i → v (eval (block j) i) ∈
    high F (v ∘ src eval block pick) rank j

variable (h : Blocks F v eval key score block pick rank)
  (cover : ∀ x, v x ≠ 0 → ∃ e i, x = eval e i)

include h cover
theorem Blocks.total : span F (Set.range v) ≤ span F (Set.range (rows)) := by
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  by_cases g : v x = 0
  · rw [g];exact zero_mem _
  obtain ⟨e,i,rfl⟩ := cover _ g
  exact span_mono (Set.image_subset_range _ _) (h.localFull e i)

theorem Blocks.traces (free : LinearIndependent F (rows))
    (better : ∀ e i t j, ord (eval e i) (eval t j) → key e < key t ∨ e = t ∧ score i < score j) :
    Trace F ord v (c) (rows) rank := by
  refine ⟨free,h.sorting,fun _ => ⟨1,one_ne_zero,by simp⟩,?_,
    fun i => h.total cover (subset_span (Set.mem_range_self i))⟩
  intro j x a _
  by_cases g : v x = 0
  · rw [g];exact zero_mem _
  obtain ⟨e,i,rfl⟩ := cover _ g
  rcases better _ _ _ _ a with p|⟨rfl,p⟩
  · apply span_mono _ (h.localFull e i)
    exact Set.image_mono fun k y => h.above _ _ (by rw [show block k = e from y];exact p)
  exact h.localUpper _ _ p
end NR15.Flag.Ordered.Pale
