import Rank2.Forest.Post
import Rank2.Forest.BfsTrees

/-!
# Building a contraction from actual stamps
A draft records only control data, including which of the proposed
links are oriented in both directions. It is determined before any
newly assembled tree has been screened.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {Y : Memory m p} {D B : Support m}
    {J : Journal Y} {C : Mid m K} {R : EntryTable m p K} {v u x : Probe p K}
    {S : Y.Stamps} {q : Y.nodes → Bool}

def Memory.Stamps.plan (S : Y.Stamps) (D : Support m) (q : Y.nodes → Bool) :
    Plan Y.forest where
  active := D
  locked := fun i => (S i).locked
  outer := fun i => (S i).edge
  join := q

theorem Memory.Stamps.legal (S : Y.Stamps) (he : Inside Y.forest.active D) (q : Y.nodes → Bool) :
    (S.plan D q).Legal := by
  refine ⟨Y.cover,he,?_⟩
  intro i a b h
  obtain ⟨_,_,_,hi,hj,hn,_⟩ := Stamp.outer_of_edge (s := S i) h
  exact ⟨hi,he _ hj,hn⟩

theorem Journal.Posted.processed {S : Y.Stamps} (hs : J.Posted S) (hj : J.Valid C R v u)
    (D : Support m) (q : Y.nodes → Bool) :
    (S.plan D q).Processed Y.frozen J.assigned J.frozen := by
  have selected : ∀ i, J.assigned i = true → Y.forest.selected i = true :=
    fun i hi => hj.selected i (of_decide_eq_true hi)
  refine ⟨Y.clear,Y.inside,selected,?_,?_,?_⟩
  · intro i hi
    have hn : i ∈ J.inner := of_decide_eq_true hi
    exact ⟨decide_eq_true (Finset.mem_union_left _ hn),hs.internal i hn⟩
  · intro i j hj' hi
    have he : i ∉ J.processed := by
      intro hp
      have hm := Y.clear i (hj.selected i hp) j hj'
      rw [hi] at hm
      contradiction
    obtain ⟨s,hh⟩ := Y.held i j hi hj'
    change (S i).locked = true
    rw [hs.untouched _ he,hh]
    rfl
  · intro i hi
    apply Stamp.occupied (s := S i)
    by_cases he : i ∈ J.processed
    · exact hs.occupied i he
    rw [hs.untouched i he]
    intro hh
    have hf := hi.resolve_right fun h => he (of_decide_eq_true h)
    rw [(Y.free i).mpr hh] at hf
    contradiction

structure Draft {Y : Memory m p} (J : Journal Y) where
  D : Support m
  extendsOld : Inside Y.forest.active D
  S : Y.Stamps
  q : Y.nodes → Bool
  marked : (S.plan D q).Processed Y.frozen J.assigned J.frozen
  snapshot : Bfs.Snapshot (S.legal extendsOld q)

namespace Draft
variable (P : Draft J)
abbrev plan : Plan Y.forest := P.S.plan P.D P.q
abbrev Nodes := P.plan.Roots
abbrev shape (r : P.Nodes) := P.plan.area r
abbrev available (r : P.Nodes) := P.plan.available r
def openForTests (r : P.Nodes) :=
  !(P.snapshot.index r).locked.1 && !(P.snapshot.index r).outer.1

theorem tests_iff (r : P.Nodes) : P.openForTests r = true ↔ P.available r := by
  have hl : (P.snapshot.index r).locked.1 = true ↔ P.plan.fromLocked r :=
    P.snapshot.locked_iff r
  have he : (P.snapshot.index r).outer.1 = true ↔ P.plan.fromOutside r :=
    P.snapshot.outer_iff r
  simp only [openForTests,Bool.and_eq_true,Bool.not_eq_true',available,Plan.available,
    ← hl,← he,Bool.not_eq_true]

theorem select_eq (ok : P.Nodes → Bool) (r : P.Nodes) :
    P.plan.select ok r = (ok r && P.openForTests r) := by
  exact Bool.eq_iff_iff.mpr (by
    simp only [Plan.select,Bool.and_eq_true,decide_eq_true_eq,P.tests_iff r,available])

abbrev tree (r : P.Nodes) := P.snapshot.tree r

theorem tree_eq : P.tree = P.plan.tree := funext fun r => P.snapshot.tree_eq r

theorem legal : P.plan.Legal := P.S.legal P.extendsOld _

def Oriented (S : Y.Stamps) (C : Mid m K) (b : Right m K) (q : Y.nodes → Bool) :=
  ∀ i a d, (S i).edge = some (a,d) →
    (q i = true ↔ orient C b a d ≠ 0 ∧ orient C b d a ≠ 0)

structure Accurate (P : Draft J) (C : Mid m K) (R : EntryTable m p K) (x : Probe p K) :
    Prop where
  live : Live P.D (R*x)
  inactive : ∀ i, P.D i = false → ∀ j c, R (i,j) c = 0
  old : ∀ i, (Y.forest.tree i).Oriented C (R*x)
  kept : P.S.Sound C R
  join : Oriented P.S C (R*x) P.q

variable {P}

theorem Accurate.sound {ok : P.Nodes → Bool} (hp : P.Accurate C R x)
    (ht : ∀ r, P.available r → (ok r = true ↔ Screen (P.shape r) C (R*x) R)) :
    P.plan.Sound C (R*x) R ok := by
  refine ⟨P.legal,hp.live,hp.inactive,hp.old,?_,?_,ht⟩
  · intro i hi
    obtain ⟨s,hs⟩ := Stamp.inner_of_lock (s := P.S i) hi
    have h := hp.kept i
    rw [hs] at h
    exact Stamp.inner_lock h
  · intro i a d h
    refine ⟨?_,hp.join i a d h⟩
    obtain ⟨_,_,_,_,_,_,he⟩ := Stamp.outer_of_edge (s := P.S i) h
    have hh := hp.kept i
    rw [he] at hh
    exact Stamp.outer_witness hh

theorem Accurate.oriented (hp : P.Accurate C R x) (r : P.Nodes) :
    (P.tree r).Oriented C (R*x) := by
  rw [P.tree_eq]
  exact (hp.sound (ok := fun t => decide (Screen (P.shape t) C (R*x) R))
    (fun _ _ => decide_eq_true_iff)).oriented r

theorem Accurate.one_way (hp : P.Accurate C R x) (r : P.Nodes)
    {i : Y.nodes} {a d : Fin m} (he : (P.S i).edge = some (a,d))
    (ha : P.shape r a = true) (hd : P.shape r d = false) :
    orient C (R*x) a d = 0 ∨ orient C (R*x) d a = 0 := by
  by_contra! hn
  have hl : P.plan.link a d := .inl (.inr ⟨i,he,(hp.join i _ _ he).mpr hn⟩)
  have hm : P.shape r d = true := (Graph.mem ..).mpr
    (((Graph.mem ..).mp ha).trans ⟨1,.single hl⟩)
  rw [hd] at hm
  contradiction

end Draft
end Rank2.Forest
