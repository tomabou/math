import GMP.Time.Search.Marks

/-!
# Invariant of one climbing stack

Marks remember the earliest visit. This stores the correct exit of a
joint block even if later visits to its root repeat the same name.
The initial segment of each stack is the arm in reverse order.
-/

namespace GMP.Search.Climb.Track

open GMP.Cost GMP.Graphic UMP.HI Ordered.Input Names

variable {n m : ℕ} {s : State (Node n m) Bit} {x z : Node n m}
  {p : Track} {e i j b : ℕ}

def nextTrack (s : State (Node n m) Bit) (x : Node n m) (p : Track) (e i : ℕ) : Track :=
  p.put e i (num (name s x i)) (num (walk s x (i+1)))

structure Recorded (s : State (Node n m) Bit) (x : Node n m) (p : Track) (e i : ℕ) :
    Prop where
  next : p.cur = num (walk s x i)
  ready : p.Ready (Tree.capacity n m) (e+1)
  stack : ∀ j < i, p.entry j = num (name s x j)
  seen : ∀ b, (p.mark b).1 = e → ∃ j < i, num (name s x j) = b
  first : ∀ j < i, (∀ a < j, name s x a ≠ name s x j) →
    p.mark (num (name s x j)) = (e,j,num (walk s x j))

theorem ready_start (s : State (Node n m) Bit) (x : Node n m)
    (h : p.Ready (Tree.capacity n m) e) :
    Recorded s x (p.beginAt (num x)) e 0 where
  next := rfl
  ready := ⟨h.marksSize,h.stackSize,fun i => Nat.lt_succ_of_lt (h.cold i)⟩
  stack _ hi := (Nat.not_lt_zero _ hi).elim
  seen b old := ((h.cold b).ne old).elim
  first _ hi := (Nat.not_lt_zero _ hi).elim

theorem Recorded.join (h : Recorded s x p e i) (j : ℕ) :
    (nextTrack s x p e i).mark j =
      if j = num (name s x i) then p.stamp e i (num (name s x i)) else p.mark j :=
  p.put_mark _ _ _ _ _ (by rw [h.ready.marksSize]; exact bound _)

theorem Recorded.preserves (h : Recorded s x p e i) (old : (p.mark b).1 = e) :
    (nextTrack s x p e i).mark b = p.mark b := by
  rw [h.join]
  split
  · next eq => subst b; simp [stamp,old]
  rfl

theorem Recorded.stamp_epoch (p : Track) (b e i : ℕ) : (p.stamp e i b).1 = e := by
  unfold stamp
  split <;> simp_all

theorem Recorded.step (h : Recorded s x p e i) (hi : i < Tree.capacity n m) :
    Recorded s x (nextTrack s x p e i) e (i+1) := by
  refine ⟨rfl,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact (put_marks_size ..).trans h.ready.marksSize
  · exact (put_stack_size ..).trans h.ready.stackSize
  · intro a
    rw [h.join]
    split
    · rw [stamp_epoch]
      exact Nat.lt_succ_self _
    exact h.ready.cold _
  · intro j hj
    rw [nextTrack,put_entry _ _ _ _ _ _ (by rwa [h.ready.stackSize])]
    split
    · next eq => rw [eq]
    · next ne => exact h.stack j (by omega)
  · intro a ha
    rw [h.join] at ha
    split at ha
    · next eq => exact ⟨i,Nat.lt_succ_self _,eq.symm⟩
    obtain ⟨j,hj,hit⟩ := h.seen a ha
    exact ⟨j,Nat.lt_succ_of_lt hj,hit⟩
  · intro j hj early
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with past|eq
    · have saved := h.first j past early
      rw [h.preserves (by rw [saved]),saved]
    subst j
    have miss : (p.mark (num (name s x i))).1 ≠ e := by
      intro seen
      obtain ⟨a,ha,eq⟩ := h.seen _ seen
      exact early a ha (Names.injective eq)
    rw [h.join,ite_eq_left rfl,stamp,ite_eq_right miss,h.next]

theorem Recorded.arm {u : Node n m} {L : List (Node n m)}
    (h : Recorded s x p e i) (r : Route s u x L) (len : L.length < i)
    (prior : ∀ a < L.length, name s x a ≠ s.block u) :
    p.mark (num (s.block u)) = (e,L.length,num u) ∧
    ∀ j, j < L.length → L[j]?.map num = some (p.entry j) := by
  have same : name s x L.length = s.block u := congrArg s.block r.last
  have a := h.first _ len (fun j hj => same.symm ▸ prior j hj)
  rw [same,r.last] at a
  refine ⟨a,?_⟩
  intro j hj
  rw [r.stack j hj,h.stack j (hj.trans len)]
  rfl

end GMP.Search.Climb.Track

