import NR15.Flag.PaleBlock

/-! A trace selected using post-shear columns is also a trace
before applying the injective shear. -/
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

variable {src₀ : J → X}
  (t : Trace F ord (L ∘ v) src₀ ((L ∘ v) ∘ src₀) rank)
  (inj : Function.Injective L)

include t inj in
theorem pull : Trace F ord v src₀ (v ∘ src₀) rank := by
  refine ⟨LinearIndependent.of_comp L t.indep,t.sorted,fun _ => ⟨1,one_ne_zero,by simp⟩,
    ?_,?_⟩
  · intro j x p g
    have u : L (v x) ∈ (high F (v ∘ src₀) rank j).map L := by
      rw [map_high]
      exact t.upper _ _ p g
    obtain ⟨_,q,r⟩ := u
    exact inj r ▸ q
  intro x
  have u : L (v x) ∈ (span F (Set.range (v ∘ src₀))).map L := by
    rw [map_span,← Set.range_comp]
    exact t.full _
  obtain ⟨_,q,r⟩ := u
  exact inj r ▸ q

open NR15.Root.Slots
variable {Y : I → Type} {r : ∀ i,Y i → ℕ} {a b : ∀ i,Y i} {π : I → ℕ}

theorem wins (w : Weak r a b) (n : b ≠ a) : Wins π r a b := by
  obtain ⟨j,e⟩ := Function.ne_iff.mp n
  exact ⟨j,(w j).resolve_left e,fun i _ => w i⟩
end NR15.Flag.Ordered.Pale
