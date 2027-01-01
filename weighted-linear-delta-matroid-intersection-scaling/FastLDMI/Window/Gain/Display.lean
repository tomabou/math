import FastLDMI.Window.Gain.Loss

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform
noncomputable section
namespace Gain
open Tier.Sectional (Closed Merges)
open Crown
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C F G E J T H U : Finset V} {m σ : V → V}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {L : Polar.Change V K}
  {x y z w : Store V K} {v : Axis V} {n b e d : ℕ}
  {D : Motion.Decision V K} {order : List V} {κ : ℕ}

/-- Extra phase charges count the new displayed hubs. A new hub
must be a child of a released component. -/
def children (z : Store V K) (E : Finset V) :=
  E.filter fun i => scatter z i = i ∧ z.m i ∈ Motor.opened z

theorem child (a : Splits E z.m (scatter z) (Motor.opened z))
    (t : Finset V) (i : V) (p : (display (release z) t).hub (inl i) ∉
      univ.image (display z t).hub) : scatter z i ∈ children z E := by
  have b : (display (release z) t).hub (inl i) ≠ (display z t).hub (inl i) :=
    fun e => p (mem_image.mpr ⟨_,mem_univ _,e.symm⟩)
  have e : (release z).m i ≠ z.m i := by
    intro q;apply b; simp [display,problem,Motion.head,q]
  have m : z.m i ∈ Motor.opened z := by
    refine Motor.mem_opened.mpr ⟨a.coarse _,?_⟩
    have p : Arbor.below z i ≠ none := fun y => e (by change scatter _ _ = _;simp [scatter,y])
    rw [below_eq (a.coarse i)]
    cases q : Arbor.below z i with
    | none => exact (p q).elim
    | some v => exact ⟨v.1,v.2,rfl⟩
  have s := a.dense i
  exact mem_filter.mpr ⟨(a.closed (s.trans (a.coarse _).symm)).mpr (root.mp (a.roots m)).1,
    a.fine _,s.symm ▸ m⟩

theorem expansion (a : Splits E z.m (scatter z) (Motor.opened z)) (t : Finset V) :
    Bound.growth (display z t) (display (release z) t) ≤ 2*bill E z.m (scatter z) := by
  have s : univ.image (display (release z) t).hub ⊆
      univ.image (display z t).hub ∪ (children z E).image inl := by
    intro i v
    obtain ⟨j,-,rfl⟩ := mem_image.mp v
    by_cases n : (display (release z) t).hub j ∈ univ.image (display z t).hub
    · exact mem_union_left _ n
    apply mem_union_right
    cases j with
    | inr k => exact (n (mem_image.mpr ⟨inr k,mem_univ _,rfl⟩)).elim
    | inl k =>
      have e : k ∉ t := fun y =>
        n (mem_image.mpr ⟨inl k,mem_univ _,by simp [display,problem,Motion.head,y]⟩)
      exact mem_image.mpr ⟨_,child a t _ n,by simp [display,problem,Motion.head,e];rfl⟩
  have p := (card_le_card s).trans (card_union_le _ _)
  have b : ((children z E).image (Sum.inl (β:=V))).card ≤ 2*bill E z.m (scatter z) :=
    card_image_le.trans a.used
  unfold Bound.growth Bound.roots
  omega

end Gain

end
end FastLDMI.Gliding
