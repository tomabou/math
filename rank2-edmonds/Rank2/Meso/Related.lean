import Rank2.Forest.Bond
import Rank2.Forest.Projected
import Rank2.Meso.Phase

/-! Only a column and its normalization representative are required. A contraction charges all missing representatives to new columns or to novel trees. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Matrix Run Code Pencil Polynomial
open Forest Internal Transfer

open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {Y Z : Memory m p} {f : Y.nodes → Z.nodes}
  {U : Finset Y.nodes} {C D : Mid m K} {b d : Right m K}
  {S T : Finset (Line m)} {j : Line m}

def rep (Y : Memory m p) (j : Line m) :=
  if h : Y.forest.active j.1 then
    let t := Y.cover.owner j.1 h
    if Y.forest.selected t then Y.forest.outPivot t else j
  else j

def needs (Y : Memory m p) (S : Finset (Line m)) := S ∪ S.image (rep Y)

theorem needs_card (Y : Memory m p) (S : Finset (Line m)) : (needs Y S).card ≤ 2*S.card := by
  rw [two_mul]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)

theorem direct (Y : Memory m p) (hj : j ∈ S) : j ∈ needs Y S :=
  Finset.mem_union_left _ hj

theorem extra (Y : Memory m p) (hj : j ∈ S) : rep Y j ∈ needs Y S :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (rep Y) hj)

theorem rep_eq {i : Y.nodes} (hi : Y.forest.selected i = true)
    (hj : Y.forest.set i j.1 = true) : rep Y j = Y.forest.outPivot i := by
  have ha := Y.cover.inside i _ hj
  simp only [rep,dite_eq_left ha,Y.cover.unique (Y.cover.owner_mem j.1 ha) hj,ite_eq_left hi]

theorem pivot_eq (hb : Bond f U C D b d) (hy : Y.Canonical b) (hz : Z.Canonical d)
    (hd : Live Z.forest.active d) {i : Y.nodes} (hi : i ∉ touched f U)
    (he : Z.forest.selected (f i) = true) : Z.forest.outPivot (f i) = Y.forest.outPivot i := by
  have hm := (unmarked hi).2.1
  rw [(hy i).1,(hz (f i)).1,hb.tree _ hm]
  have transport {A B : Support m} (T : Tree A) (e : A = B) :
      let T' : Tree B := e ▸ T
      T'.outputPos d = T.outputPos d := by
    subst B
    rfl
  rw [transport _ hm]
  exact (hb.similar i hi (hb.prev i hm he)).pivot
    (fun j hj => hd _ (hb.carry.monotone _ (Y.cover.inside i j hj)))

theorem charged_rep (hb : Bond f U C D b d) (hy : Y.Canonical b) (hz : Z.Canonical d)
    (hd : Live Z.forest.active d) (hj : j ∈ S) :
    rep Z j ∈ needs Y S ∨ rep Z j ∈ (novel f U).image Z.forest.outPivot := by
  unfold rep
  split
  · next ha =>
    let t := Z.cover.owner j.1 ha
    have ht := Z.cover.owner_mem j.1 ha
    dsimp only
    split
    · next he =>
      by_cases hn : t ∈ novel f U
      · exact Or.inr (Finset.mem_image_of_mem Z.forest.outPivot hn)
      obtain ⟨i,hi,hu⟩ := old_or_novel hn
      change Z.forest.selected t = true at he
      change Z.forest.set t j.1 = true at ht
      change Z.forest.outPivot t ∈ _ ∨ _
      rw [←hi] at he ht ⊢
      have hm := (unmarked hu).2.1
      rw [←hm] at ht
      rw [pivot_eq hb hy hz hd hu he,←rep_eq (hb.prev i hm he) ht]
      exact Or.inl (extra Y hj)
    · exact Or.inl (direct Y hj)
  · exact Or.inl (direct Y hj)

theorem needs_added (hb : Bond f U C D b d) (hy : Y.Canonical b) (hz : Z.Canonical d)
    (hd : Live Z.forest.active d) (S T : Finset (Line m)) :
    (needs Z T \ needs Y S).card ≤ 2*(T \ S).card + (novel f U).card := by
  have hu : needs Z T \ needs Y S ⊆ needs Z (T \ S) ∪ (novel f U).image Z.forest.outPivot := by
    intro j hj
    obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
    rcases Finset.mem_union.mp hj with hj|hj
    · exact Finset.mem_union_left _ (direct Z (Finset.mem_sdiff.mpr ⟨hj,fun h => hn (direct Y h)⟩))
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    by_cases hs : k ∈ S
    · exact Finset.mem_union_right _ ((charged_rep hb hy hz hd hs).resolve_left hn)
    exact Finset.mem_union_left _ (extra Z (Finset.mem_sdiff.mpr ⟨hk,hs⟩))
  exact (Finset.card_le_card hu).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (needs_card ..) Finset.card_image_le))

end Rank2.Meso.Cache
