import NR15.Tier.Layer

/-!
Projecting a family can only discard labels of the common greedy profile.
This allows all equality witnesses to be read once before projecting to
the ordinary problem. A decoder need only be a left inverse on the actual
response columns.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Set Submodule

variable {F Y J K M N W : Type} [Field F] [LinearOrder K] [Preorder W]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {v : Y → M} {w : Y → W} {key : Y → K} {c : J → Y}

theorem greedy_map_of_left (f : M →ₗ[F] N) (g : N →ₗ[F] M)
    (h : ∀ y, g (f (v y)) = v y) (key : Y → K) :
    greedy F (f ∘ v) key = greedy F v key := by
  apply Set.Subset.antisymm (greedy_map_subset _ _ _)
  have e : g ∘ (f ∘ v) = v := funext h
  simpa only [e] using greedy_map_subset g (f ∘ v) key

theorem greedy_precomp_subset (F : Type) [Field F] [Module F M]
    (v : Y → M) (key : Y → K) (c : J → Y) {i : J}
    (h : c i ∈ greedy F v key) :
    i ∈ greedy F (v ∘ c) (key ∘ c) := by
  intro hn
  apply h
  have inc : before F (v ∘ c) (key ∘ c) i ≤ before F v key (c i) :=
    before_le fun _ hx => mem_before F v hx
  exact inc hn

theorem greedy_precomp_surj (F : Type) [Field F] [Module F M]
    (v : Y → M) (key : Y → K) (c : J → Y) (s : Function.Surjective c) {i : J} :
    i ∈ greedy F (v ∘ c) (key ∘ c) ↔ c i ∈ greedy F v key := by
  refine ⟨fun h hn => ?_, greedy_precomp_subset F v key c⟩
  apply h
  have inc : before F v key (c i) ≤ before F (v ∘ c) (key ∘ c) i := by
    apply before_le
    intro x hx
    obtain ⟨j, rfl⟩ := s x
    exact mem_before (key := key ∘ c) (x := j) (y := i) F (v ∘ c) hx
  exact inc hn

theorem complete_of_contains [Finite Y] (h : greedy F v key ⊆ range c)
    (ord : ∀ x y, key x < key y → w y ≤ w x) (d : W) :
    above F (v ∘ c) (w ∘ c) d = above F v w d := by
  apply le_antisymm (above_comp_le _ _ _ _ _)
  rw [← greedy_complete F v ord d]
  apply above_le
  rintro ⟨x, hx⟩ hd
  obtain ⟨j, e⟩ := h hx
  change d ≤ w x at hd
  change v x ∈ _
  rw [← e] at hd ⊢
  exact mem_above (w := w ∘ c) (y := j) F (v ∘ c) hd

theorem Tiers.of_complete {L : Type} {g : L → J}
    (h : Tiers F (v ∘ c) (w ∘ c) g)
    (eq : ∀ d, above F (v ∘ c) (w ∘ c) d = above F v w d) :
    Tiers F v w (c ∘ g) :=
  ⟨h.independent, fun d => (h.complete d).trans (eq d)⟩

theorem Tiers.project [Finite Y] [Finite J]
    (f : M →ₗ[F] N) (inc : greedy F v key ⊆ range c)
    (inj : Function.Injective (key ∘ c))
    (ord : ∀ x y, key x < key y → w y ≤ w x) :
    Tiers F (f ∘ v) w (c ∘ ((↑) : greedy F ((f ∘ v) ∘ c) (key ∘ c) → J)) := by
  apply Tiers.of_complete
  · exact greedy_tiers F _ inj (fun i j h => ord (c i) (c j) h)
  · exact complete_of_contains ((greedy_map_subset f v key).trans inc) ord

/-- The labels enumerated in terminal coordinates suffice for the original
problem even after applying the output projection. Column-dependent nonzero
factors in the odd responses are immaterial. -/
theorem Tiers.from_terminal {I : Type} [Fintype I] [DecidableEq I]
    [Finite Y] [Finite J] {u : Y → I → F} {a : I → ℤ} {cost : Y → ℤ}
    (decode : (I → F) →ₗ[F] M) (encode : M →ₗ[F] I → F)
    (left : ∀ y, encode (decode (u y)) = u y)
    (sc : ∀ y, ∃ t : F, t ≠ 0 ∧ v y = t • decode (u y))
    (lo : Lower a cost u) (ht : Hits a cost u)
    (inj : Function.Injective key) (ord : ∀ x y, key x < key y → cost x ≤ cost y)
    (wt : ∀ x y, key x < key y → w y ≤ w x)
    (labels : range c = greedy F (equalPart a cost u) key) (ci : Function.Injective c)
    (f : M →ₗ[F] N) :
    Tiers F (f ∘ v) w (c ∘ ((↑) : greedy F ((f ∘ v) ∘ c) (key ∘ c) → J)) ∧
      range c = greedy F v key := by
  have eg : range c = greedy F v key := by
    rw [labels, greedy_equalPart inj lo ht ord,
      greedy_of_rescale (v := decode ∘ u) F sc key, greedy_map_of_left decode encode left]
  exact ⟨Tiers.project f eg.ge (inj.comp ci) wt, eg⟩

end NR15.Tier
