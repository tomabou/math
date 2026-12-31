import Rank2.Forest.ExposureFixed

/-! In the component of a nonzero defect with fixed first
vertex, every boundary vertex is a neighbor of that vertex.
Consequently the complement is also connected. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

variable {X Y T V : Set (Fin m)}


structure Side (W : Cells m K) (y : Fin m) (X : Set (Fin m)) : Prop where
  large : ∀ u ∈ X, defect W y u ≠ 0
  spread : Star.Spread (Edge W) X
  out : ∀ ⦃u t⦄, u ∈ X → t ∉ X → Edge W u t → Edge W y t

theorem Side.away (h : Side W y X) (hg : Good W) : y ∉ X :=
  fun he => hg.distinct (h.large _ he) rfl

theorem Side.to_y (h : Side W y X) (hg : Good W) (hc : Star.Spread (Edge W) Set.univ)
    (hx : X.Nonempty) (ht : T ⊆ Xᶜ) (hn : T.Nonempty)
    (hs : Star.Stable (Edge W) Xᶜ T) : y ∈ T := by
  have hne : T ≠ Set.univ := by
    obtain ⟨i,hi⟩ := hx
    intro e
    exact ht (show i ∈ T by rw [e]; trivial) hi
  obtain ⟨t,h₁,u,h₂,e⟩ := hc.edge (Set.subset_univ _) hn hne
  have hu : u ∈ X := by
    by_contra he
    exact h₂.2 (hs _ h₁ _ he e)
  exact hs _ h₁ _ (h.away hg) (hg.reverse (h.out hu (ht h₁) (hg.reverse e)))

theorem Side.other (h : Side W y X) (hg : Good W) (hc : Star.Spread (Edge W) Set.univ)
    (hx : X.Nonempty) : Star.Spread (Edge W) Xᶜ := by
  intro T ht hn hs
  have hy := h.to_y hg hc hx ht hn hs
  apply Set.Subset.antisymm ht
  intro i hi
  by_contra he
  have hs' := hs.diff ht (fun _ _ _ _ h => hg.reverse h)
  exact (h.to_y hg hc hx Set.sdiff_subset ⟨i,hi,he⟩ hs').2 hy

theorem side (hg : Good W) (hf : Fork W x y r) (he : Edge W x u) (hn : ¬Edge W y u) :
    ∃ X, Side W y X ∧ x ∈ X ∧ u ∈ X := by
  let V := {i | defect W y i ≠ 0}
  let X := Star.group (Edge W) V x
  have hx : x ∈ V := hf.small
  have hu : u ∈ V := fun h => hf.small ((hg.same (hg.absent hf.small) hn he).trans h)
  have hx' : x ∈ X := Star.inside _ hx
  have hs := Star.group_stable (Edge W) V x
  have hh : Star.Spread (Edge W) X := spread_group (fun _ _ _ _ e => hg.reverse e) hx
  refine ⟨X,⟨fun i hi => hi.1,hh,?_⟩,hx',hs _ hx' _ hu he⟩
  intro i j hi hj e
  apply hg.boundary hi.1 e
  by_contra h
  exact hj (hs _ hi _ h e)

end Rank2.Expose

