import Rank2.Forest.Bond

/-!
# Tracking the original components of an epoch
Once an original component is marked, its representative rows are
retained. Before it is marked, its support has not changed, so charging
it to a current component is injective even after many contractions.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Charge
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {O Y Z : Memory m p}

structure Tracks (O Y : Memory m p) where
  whereAt : O.nodes → Y.nodes
  carry : Carries O.forest Y.forest whereAt
  banked : Finset O.nodes
  untouched : ∀ i ∉ banked, O.forest.set i = Y.forest.set (whereAt i)
  locked : ∀ i, (O.stamp i).locked = true → (Y.stamp (whereAt i)).locked = true

namespace Tracks

def beginAt (O : Memory m p) : Tracks O O :=
  ⟨id,⟨O.cover,O.cover,fun _ => Inside.refl _⟩,∅,fun _ _ => rfl,fun _ h => h⟩

variable {H : Tracks O Y} {f : Y.nodes → Z.nodes} {S : Finset Y.nodes}

theorem one (H : Tracks O Y) {i : O.nodes} {j : Y.nodes} {v : Fin m}
    (hi : O.forest.set i v = true) (hj : Y.forest.set j v = true) :
    H.whereAt i = j := Y.cover.unique (H.carry.move i v hi) hj

theorem of_inside (H : Tracks O Y) {i : O.nodes} {j : Y.nodes}
    (h : Inside (O.forest.set i) (Y.forest.set j)) : H.whereAt i = j :=
  H.one (O.forest.tree i).mem (h _ (O.forest.tree i).mem)

theorem inject (H : Tracks O Y) {i j : O.nodes} (hi : i ∉ H.banked)
    (he : H.whereAt i = H.whereAt j) : i = j := by
  apply O.cover.unique _ (O.forest.tree j).mem
  rw [H.untouched i hi,he]
  exact H.carry.move _ _ (O.forest.tree j).mem

def stays {I : Type} (H : Tracks O Y) (S : Finset Y.nodes) (f : Y.nodes → I)
    (b : I → Support m) (i : O.nodes) : Prop :=
  i ∉ H.banked ∧ H.whereAt i ∉ S ∧ Y.forest.set (H.whereAt i) = b (f (H.whereAt i))

def extras {I : Type} (H : Tracks O Y) (S : Finset Y.nodes) (f : Y.nodes → I)
    (b : I → Support m) : Finset O.nodes :=
  Finset.univ.filter fun i => i ∉ H.banked ∧ ¬H.stays S f b i

theorem extras_le (H : Tracks O Y) (S : Finset Y.nodes) (f : Y.nodes → Z.nodes) :
    (H.extras S f Z.forest.set).card ≤ S.card + number (growing f) := by
  let E := Finset.univ.filter fun i => growing f i
  refine le_trans ?_ (Finset.card_union_le S E)
  refine Finset.card_le_card_of_injOn H.whereAt ?_ ?_
  · intro i hi
    obtain ⟨_,hn,he⟩ := Finset.mem_filter.mp hi
    by_cases hu : H.whereAt i ∈ S
    · exact Finset.mem_union_left _ hu
    have hx : Y.forest.set (H.whereAt i) ≠ Z.forest.set (f (H.whereAt i)) :=
      fun e => he ⟨hn,hu,e⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hx⟩)
  · intro i hi _ _ he
    exact H.inject (Finset.mem_filter.mp hi).2.1 he

def Aligned (H : Tracks O Y) (a b : Right m K) :=
  ∀ i ∉ H.banked, Y.forest.selected (H.whereAt i) = true →
    Coherent (O.forest.set i) b a

theorem begin_aligned (O : Memory m p) (b : Right m K) : (beginAt O).Aligned b b :=
  fun _ _ _ => ⟨1,by simp⟩

end Tracks
end Rank2.Forest
