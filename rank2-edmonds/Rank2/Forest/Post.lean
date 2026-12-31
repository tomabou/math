import Rank2.Forest.Flight

/-!
# Updating the stamps before contraction
The journal supplies actual columns through a paid search on a
materialized strip. Its records have priority over the retained
stamps. This reclassification uses only already computed labels.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {Y : Memory m p} {D B : Support m}
    {J : Journal Y} {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}

def Memory.Stamps (Y : Memory m p) :=
  ∀ i, Stamp Y.forest.active (Y.forest.set i) (Fin p)

def Memory.Stamps.Sound (S : Y.Stamps) (C : Mid m K) (R : EntryTable m p K) :=
  ∀ i, Stamp.Valid C R (S i)

theorem Memory.clear (Y : Memory m p) : Charge.Clear Y.forest Y.frozen := by
  intro i hi j hj
  by_contra! hn
  obtain ⟨s,he⟩ := Y.held i j (by simpa using hn) hj
  rw [(Y.free i).mp hi] at he
  contradiction

namespace Stamp

def locked : Stamp D B (Fin p) → Bool
  | .inner _ => true
  | _ => false

def edge : Stamp D B (Fin p) → Option (Fin m × Fin m)
  | .outer i j _ _ _ _ _ _ => some (i,j)
  | _ => none

theorem occupied {s : Stamp D B (Fin p)} (hs : s ≠ .free) :
    s.locked = true ∨ ∃ i j, s.edge = some (i,j) := by
  cases s <;> simp_all [locked,edge]

theorem inner_of_lock {s : Stamp D B (Fin p)} (hs : s.locked = true) :
    ∃ e, s = .inner e := by cases s <;> simp_all [locked]

theorem outer_of_edge {s : Stamp D B (Fin p)} {i j : Fin m} (hs : s.edge = some (i,j)) :
    ∃ (c d : Fin p) (b : Bool) (hi : B i = true) (hj : D j = true) (he : B j = false),
      s = .outer i j c d b hi hj he := by
  cases s with
  | outer a b c d mode ha hb he =>
    change some (a,b) = some (i,j) at hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact ⟨_,_,_,_,_,_,rfl⟩
  | _ => simp [edge] at hs

end Stamp

namespace Journal

def Proper (J : Journal Y) :=
  ∀ i : J.outer, Y.forest.set i.val (J.test i).i = true ∧
    Y.forest.set i.val (J.test i).j = false ∧ Y.forest.active (J.test i).j = true

theorem Valid.proper (hj : J.Valid C R v u) : J.Proper :=
  fun i => ⟨(hj.outside i).1,(hj.outside i).2.1,(hj.outside i).2.2.1⟩

abbrev Columns (J : Journal Y) := J.outer → Fin p × Fin p

def Actual (J : Journal Y) (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K)
    (f : J.Columns) := ∀ i, (J.test i).Actual (Board.place C R v u) (f i)

def post (J : Journal Y) (h : J.Proper) (f : J.Columns) : Y.Stamps :=
  fun i => if hi : i ∈ J.inner then .inner (J.proofAt ⟨i,hi⟩)
    else if he : i ∈ J.outer then
      let j : J.outer := ⟨i,he⟩
      let t := J.test j
      .outer t.i t.j (f j).1 (f j).2 t.mode (h j).1 (h j).2.2 (h j).2.1
    else Y.stamp i

structure Posted (J : Journal Y) (S : Y.Stamps) : Prop where
  internal : ∀ i ∈ J.inner, (S i).locked = true
  occupied : ∀ i ∈ J.processed, S i ≠ .free
  untouched : ∀ i ∉ J.processed, S i = Y.stamp i

theorem posted (J : Journal Y) (h : J.Proper) (f : J.Columns) :
    J.Posted (J.post h f) := by
  refine ⟨fun i hi => by simp [post,hi,Stamp.locked],?_,?_⟩
  · intro i hi
    unfold post
    split
    · simp
    · next hn =>
      rw [dite_eq_left ((Finset.mem_union.mp hi).resolve_left hn)]
      simp
  · intro i hi
    simp [processed] at hi
    simp [post,hi]

theorem Valid.post_sound {f : J.Columns} (hj : J.Valid C R v u)
    (hy : Y.Compatible C R v) (hf : J.Actual C R v u f) :
    (J.post hj.proper f).Sound C R := by
  intro i
  unfold post
  split
  · next hi => exact hj.sealed ⟨i,hi⟩
  · split
    · next he =>
      let j : J.outer := ⟨i,he⟩
      apply (Stamp.valid_iff (v := v) (u := u) _).mp
      rw [Stamp.guards,clear_cons,Test.value_single]
      exact ⟨hf j,Circuit.clear_nil⟩
    · exact hy.kept i

end Journal
end Rank2.Forest
