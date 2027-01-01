import FastLDMI.Tier.Install.Location

/-! # Charging all still folded coordinates to the current boundary -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Pulse Rewrite Install Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


theorem large (w : Stop policy x) : Rewrite.Large x policy.threshold := by
  intro h g
  obtain ⟨s,b⟩ := (mem_frontier ..).mp g
  cases y : x.nodes h with
  | point | pair => rw [y] at b; contradiction
  | fork => exact w.large s y

theorem limit (w : Stop policy x) (p : Fintype.card V ≤ policy.threshold^2)
    (q : 0 < policy.threshold) : (frontier x).card ≤ policy.threshold := by
  have a : frontier x ⊆ Traverse.boundary policy x := by
    intro i g
    obtain ⟨h,b⟩ := (mem_frontier ..).mp g
    refine Traverse.mem_boundary.mpr ⟨h,large w _ g,?_⟩
    cases y : x.nodes i with
    | point | pair => rw [y] at b; contradiction
    | fork => exact ⟨_,_,_,_,rfl⟩
  rw [sq] at p
  exact (Finset.card_le_card a).trans (Nat.le_of_mul_le_mul_left
    ((Traverse.boundary_le policy x).trans p) q)

theorem choice_size (g : ∀ i, x.m (x.m i) = x.m i) (a : Choice x D θ) :
    D.card ≤ (physical x D).card + 2*(frontier x).card := by
  let B := frontier x
  have u : D ⊆ physical x D ∪ (B ∪ B.image θ) := by
    intro i h
    by_cases v : folded (x.nodes (x.m i))
    · apply mem_union_right
      have f : x.m i ∈ B := (mem_frontier ..).mpr ⟨g _,v⟩
      have w := (a.hub _ (g i) v i rfl).mp h
      rw [pattern,mem_symmDiff,mem_singleton,mem_singleton] at w
      exact mem_union.mpr (w.elim (fun y => Or.inr (mem_image.mpr ⟨_,f,y.1.symm⟩))
        (fun y => Or.inl (y.1.symm ▸ f)))
    exact mem_union_left _ ((mem_physical ..).mpr ⟨h,v⟩)
  have t := (card_le_card u).trans (card_union_le ..)
  have b := (card_union_le B (B.image θ)).trans
    (Nat.add_le_add_left card_image_le B.card)
  change D.card ≤ _ + 2*B.card
  omega

omit [Field K] in
theorem card_pull (e : V ≃ Fin m) (T : Finset (Fin m)) : (pull e T).card = T.card := by
  have y : (pull e T).image e = T := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [e.injective.eq_iff]
  exact (card_image_of_injective _ e.injective).symm.trans (congrArg Finset.card y)


end
end FastLDMI.Tier.Flux
