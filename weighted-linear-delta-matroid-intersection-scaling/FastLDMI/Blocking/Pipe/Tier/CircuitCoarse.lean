import FastLDMI.Blocking.Pipe.Tier.LiteRooms

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

theorem same_image (eq : U.image χ = V.image χ) : SameClass χ U ↔ SameClass χ V := by
  have a (M : Finset I) : SameClass χ M ↔ (M.image χ).card ≤ 1 := by
    rw [Finset.card_le_one]
    constructor
    · intro h a p b q
      obtain ⟨i,x,rfl⟩ := mem_image.mp p
      obtain ⟨j,y,rfl⟩ := mem_image.mp q
      exact h i x j y
    intro h i p j q
    exact h _ (mem_image_of_mem _ p) _ (mem_image_of_mem _ q)
  rw [a,a,eq]

theorem projected (a : Coarse T φ χ) (u : U ⊆ T) :
    U.image χ = (cluster T φ U).image χ := by
  refine Subset.antisymm (image_mono χ (clustered u)) ?_
  intro z p
  obtain ⟨i,v,rfl⟩ := mem_image.mp p
  obtain ⟨b,c⟩ := in_cluster.mp v
  obtain ⟨j,k,e⟩ := mem_image.mp c
  exact mem_image.mpr ⟨j,k,a j (u k) i b e⟩

theorem atom (a : Coarse T φ χ) (u : i ∈ T) :
    ({i} : Finset I).image χ = (fiber T φ i).image χ := by
  refine Subset.antisymm (image_mono χ (singleton_subset_iff.mpr (self_fiber u))) ?_
  intro z p
  obtain ⟨j,v,rfl⟩ := mem_image.mp p
  obtain ⟨b,c⟩ := in_fiber.mp v
  exact mem_image.mpr ⟨i,mem_singleton_self i,a i u j b c.symm⟩

variable [Fintype I]

theorem merged (p : Palette A S L φ) (a : Coarse (L \ S) φ χ)
    (u : U ⊆ L \ S) (g : SameClass χ U) : Coarse (L \ S) (over (L \ S) φ U) χ := by
  have h := (same_image (projected a u)).mp g
  intro i s j t e
  have k := in_fiber.mpr ⟨s,e⟩
  by_cases r : j ∈ cluster (L \ S) φ U
  · rw [over,p.repaint_fiber_in r] at k
    exact h i k j r
  rw [over,p.repaint_fiber_out t r] at k
  exact a i s j t (in_fiber.mp k).2

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
