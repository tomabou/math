import GMP.Time.Search.Meet

/-!
# Strict descent on each climbing stack

Predecessor ranks cannot increase on an upward jump. There can be no
tie within the trimmed stack, because two equal labeled predecessors
are the same vertex and the next block names would then coincide.
A tie between the stacks can only be at their final entries.
-/

namespace GMP.Search.Climb

open UMP.HI GMP.Graphic

variable {V F : Type} {s : State V F} {x y u v z : V} {p : List V} {f : Fork V}
  {c : Config V} {i j : ℕ}

theorem Route.at_index (r : Route s u x p) (i : ℕ) (hi : i < p.length) :
    p[i] = name s x i :=
  Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (r.stack _ hi))

theorem Route.index (r : Route s u x p) (hz : z ∈ p) :
    ∃ i < p.length, z = name s x i := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hz
  exact ⟨i,hi,eq.symm.trans (r.at_index _ hi)⟩

structure Flight (s : State V F) (u x : V) (p : List V) : Prop extends Route s u x p where
  simple : p.Nodup
  outside : s.block u ∉ p

theorem Meet.high_flight (h : Meet s x y f) :
    Flight s f.left x (pending s f.high) := by
  refine ⟨h.left,h.high_set,?_⟩
  intro mem
  obtain ⟨i,hi,eq⟩ := h.left.index mem
  apply h.high i hi (steps s f.low)
  rw [← eq,← h.equal,name,steps,h.left.last]

theorem Meet.low_flight (h : Meet s x y f) :
    Flight s f.right y (pending s f.low) := by
  refine ⟨h.right,h.low_set,?_⟩
  intro mem
  obtain ⟨j,hj,eq⟩ := h.right.index mem
  apply h.low j hj (steps s f.high)
  rw [← eq,h.equal,name,steps,h.right.last]

theorem Flight.neq (a : Flight s u x p) (hi : i < j) (hj : j ≤ p.length) :
    name s x i ≠ name s x j := by
  intro eq
  rcases hj.eq_or_lt with last|earlier
  · subst j
    apply a.outside
    rw [← a.last]
    change name s x p.length ∈ p
    rw [← eq]
    exact a.member hi
  have a1 := a.stack i (hi.trans earlier)
  have a2 := a.stack j earlier
  rw [eq] at a1
  exact hi.ne ((a.simple.getElem?_inj (hi.trans earlier)).mp (a1.trans a2.symm))

def key (c : Config V) (s : State V F) (z : V) := c.rank s (s.parent z)

variable [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]

theorem Flight.strict (a : Flight s u x p) (core : c.Core s) (ord : c.BlockOrder s)
    (known : ∀ z ∈ p, s.known z = true) (hi : i+1 < p.length) :
    key c s (name s x (i+1)) < key c s (name s x i) := by
  have la := core.ord.pred _ (known _ (a.member (Nat.lt_of_succ_lt hi)))
  have lb := core.ord.pred _ (known _ (a.member hi))
  refine lt_of_le_of_ne (ord.label _ la) ?_
  intro same
  have eq : s.parent (name s x (i+1)) = s.parent (name s x i) := core.ord.unique _ _ lb la same
  exact a.neq (Nat.lt_succ_self (i+1)) hi (congrArg s.block eq.symm)

theorem Flight.steep (a : Flight s u x p) (core : c.Core s) (ord : c.BlockOrder s)
    (known : ∀ z ∈ p, s.known z = true) (hij : i < j) (hj : j < p.length) :
    key c s (name s x j) < key c s (name s x i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := a.strict core ord known hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with lt|eq
    · exact step.trans (ih lt (Nat.lt_of_succ_lt hj))
    · exact eq.symm ▸ step

theorem Flight.sorted (a : Flight s u x p) (core : c.Core s) (ord : c.BlockOrder s)
    (known : ∀ z ∈ p, s.known z = true) :
    p.Pairwise fun z v => key c s v < key c s z := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
  rw [a.at_index i hi,a.at_index j hj]
  exact a.steep core ord known lt hj

omit [DecidableEq V] [Fintype V] [Field F] [DecidableEq F] in
theorem Meet.ends (h : Meet s x y f) (a : z ∈ pending s f.high) (b : v ∈ pending s f.low)
    (same : s.parent z = s.parent v) :
    f.left = f.right ∧ z ∈ (pending s f.high).getLast? ∧ v ∈ (pending s f.low).getLast? := by
  obtain ⟨i,hi,rfl⟩ := h.left.index a
  obtain ⟨j,hj,rfl⟩ := h.right.index b
  obtain ⟨li,lj⟩ := h.first (i := i+1) (j := j+1) (congrArg s.block same)
  have ei : (pending s f.high).length = i+1 := Nat.le_antisymm li hi
  have ej : (pending s f.low).length = j+1 := Nat.le_antisymm lj hj
  refine ⟨?_,?_,?_⟩
  · rw [← h.left.last,← h.right.last,ei,ej]
    exact same
  · rw [Option.mem_def,List.getLast?_eq_getElem?,ei,Nat.add_sub_cancel,h.left.stack i hi]
  · rw [Option.mem_def,List.getLast?_eq_getElem?,ej,Nat.add_sub_cancel,h.right.stack j hj]

end GMP.Search.Climb
