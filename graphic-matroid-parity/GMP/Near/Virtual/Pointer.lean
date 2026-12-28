import GMP.Near.Virtual.Peak

/-!
# Persistence of virtual parent and depth assignments
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Near.Sample GMP.Near.Radix

structure Pointer (s : Store) (a : Tape) (z : Journal) (u : ℕ) : Prop where
  predecessor : Peak s a (Upper s a u) (parent z u)
  step : depth z u = nextDepth z (parent z u)
  bound : depth z u ≤ (node s (idAt a u)).depth

structure Track (s : Store) (a q : Tape) (b : Array ℕ) (i : ℕ) (w : State) : Prop where
  size : w.2.size = events a q
  top : Peak s a (Open a b i) w.1
  trace : ∀ e < events a q, position b e < i →
    Peak s a (Open a b (position b e+1)) (current w.2 e)
  link : ∀ u, Live a u → position b (enter u) < i → Pointer s a w.2 u

variable {s : Store} {a q : Tape} {b : Array ℕ} {R N K H u v w i j e t : ℕ}
  {z : Journal} {p : State} {y : Entry}

theorem record_here (lt : e < z.size) (y : Entry) :
    record (z.setIfInBounds e y) e = y := by
  simp [record,lt]

theorem record_old (ne : e ≠ i) (z : Journal) (y : Entry) :
    record (z.setIfInBounds e y) i = record z i := by
  simp [record,ne]

theorem Pointer.active (ptr : Pointer s a z u) (ne : parent z u ≠ 0) :
    Upper s a u (parent z u) := ptr.predecessor.1.resolve_left ne

theorem Pointer.depth_parent (ptr : Pointer s a z u) (ne : parent z u ≠ 0) :
    depth z u = depth z (parent z u)+1 := by rw [ptr.step,nextDepth,ite_eq_right ne]

theorem Pointer.preserve (ptr : Pointer s a z u) (h : Sweep s a q R N K H b)
    (hu : Live a u) (old : position b (enter u) < position b e) (y : Entry) :
    Pointer s a (z.setIfInBounds e y) u := by
  have ne : e ≠ enter u := (mt (congrArg (position b)) old.ne.symm)
  have dp : depth (z.setIfInBounds e y) u = depth z u := by rw [depth,record_old ne]; rfl
  have par : parent (z.setIfInBounds e y) u = parent z u := by rw [parent,record_old ne]; rfl
  constructor
  · rw [par]
    exact ptr.predecessor
  · rw [dp,par,ptr.step]
    by_cases empty : parent z u = 0
    · simp [nextDepth,empty]
    obtain ⟨live,strict⟩ := ptr.active empty
    have lt := (h.nested live hu strict).1.trans old
    have diff : e ≠ enter (parent z u) := mt (congrArg (position b)) lt.ne.symm
    simp only [nextDepth,depth,record_old diff]
  exact dp.trans_le ptr.bound

theorem next_enter (hu : Live a u) (t : ℕ) (z : Journal) :
    next a t z (enter u) = (t,nextDepth z t,u) := by
  simp only [next,enter,show 2*u/2 = u by omega,ite_eq_right hu]
  rw [ite_eq_left (by omega)]

theorem next_leave (hu : Live a u) (t : ℕ) (z : Journal) :
    next a t z (leave u) = (0,0,parent z u) := by
  simp only [next,leave,show (2*u+1)/2 = u by omega,ite_eq_right hu]
  rw [ite_eq_right (by omega)]

theorem Track.push (st : Track s a q b (position b (enter u)) p)
    (h : Sweep s a q R N K H b) (hu : Live a u) :
    Pointer s a (advance a p (enter u)).2 u := by
  have lt := (enter_lt hu q).trans_eq st.size.symm
  have pred : Peak s a (Upper s a u) p.1 := st.top.congr (fun _ => h.enter_open hu)
  have now : record (advance a p (enter u)).2 (enter u) = (p.1,nextDepth p.2 p.1,u) := by
    exact (record_here lt _).trans (next_enter hu _ _)
  have pa : parent (advance a p (enter u)).2 u = p.1 := congrArg Prod.fst now
  have de : depth (advance a p (enter u)).2 u = nextDepth p.2 p.1 :=
    congrArg (fun x : Entry => x.2.1) now
  constructor
  · rw [pa]
    exact pred
  · rw [de,pa]
    by_cases empty : p.1 = 0
    · simp [nextDepth,empty]
    have link := pred.1.resolve_left empty
    have ne : enter u ≠ enter p.1 := by have := link.2.2; unfold enter; omega
    simp only [nextDepth,depth,advance,record_old ne]
  rw [de,nextDepth]
  split
  · exact Nat.zero_le _
  next ne =>
    obtain ⟨live,strict⟩ := pred.1.resolve_left ne
    have old := st.link _ live (h.nested live hu strict).1
    exact old.bound.trans_lt (strict.deeper h.reg live hu)

end GMP.Near.Virtual
