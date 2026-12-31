import Rank2.Forest.Tracks

/-! Behaviour of marked and unmarked trees under a step. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tracks
open Internal Charge
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {O Y Z : Memory m p}
    {f : Y.nodes → Z.nodes} {H : Tracks O Y} {S : Finset Y.nodes}
    {a b d : Right m K} {C D : Mid m K}

def Holds (f : Y.nodes → Z.nodes) :=
  ∀ i, (Y.stamp i).locked = true → (Z.stamp (f i)).locked = true

def nextAt (H : Tracks O Y) (S : Finset Y.nodes) (h : Carries Y.forest Z.forest f)
    (hL : Holds f) : Tracks O Z where
  whereAt := f ∘ H.whereAt
  carry := ⟨O.cover,Z.cover,fun i => (H.carry.move i).trans (h.move _)⟩
  banked := H.banked ∪ H.extras S f Z.forest.set
  untouched := by
    intro i hi
    have hu := Finset.notMem_union.mp hi
    have he : H.stays S f Z.forest.set i :=
      by_contra fun hn => hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,hn⟩)
    exact (H.untouched _ hu.1).trans he.2.2
  locked := fun i hi => hL _ (H.locked i hi)

variable {h : Carries Y.forest Z.forest f} {hL : Holds f}

theorem was_untouched {i : O.nodes} (hi : i ∉ (H.nextAt S h hL).banked) :
    H.stays S f Z.forest.set i := by
  have hu := Finset.notMem_union.mp hi
  exact by_contra fun hn => hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,hn⟩)

theorem Aligned.next (hh : H.Aligned a b) (hb : Bond f S C D b d) (hl : Live Z.forest.active d)
    (hL : Holds f) : (H.nextAt S hb.carry hL).Aligned a d := by
  intro i hi hs
  obtain ⟨hn,ht,he⟩ := was_untouched hi
  have hx : Z.forest.selected (f (H.whereAt i)) = true := hs
  have hu := hb.prev _ he hx
  have hm : H.whereAt i ∉ touched f S := by
    simp [touched,marked,growing,lost,ht,he,hx]
  have hs' := (hb.similar _ hm hu).symm
    (fun j hj => hl _ (hb.carry.monotone _ (Y.cover.inside _ _ hj)))
  refine Coherent.trans ?_ (hh _ hn hu)
  rw [H.untouched _ hn]
  exact hs'.along

theorem into (H : Tracks O Y) (S : Finset Y.nodes) (h : Carries Y.forest Z.forest f)
    (hL : Holds f) :
    (H.nextAt S h hL).banked = H.banked ∪ H.extras S f Z.forest.set := rfl

end Rank2.Forest.Tracks
