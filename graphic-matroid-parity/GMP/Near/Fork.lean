import GMP.Near.Physical

/-!
# A fork is represented by a single crossing gap

The increasing sequence of sampled leaf ranks contains at most one
adjacent pair crossing the dividing point of a given fork.
-/

namespace GMP.Near

open GMP.Cluster

def middle (s : Store) (i : ℕ) := (node s (node s i).right).first

def port (s : Store) (i : ℕ) (side : Bool) :=
  if side then (node s i).right else (node s i).left

def pivot (s : Store) (e f : ℕ) :=
  (lca s (leafNode s e).1 (leafNode s f).1).1

structure Spans (s : Store) (N i e f : ℕ) : Prop where
  big : N < i
  left : owns s (node s i).left e
  right : owns s (node s i).right f

variable {s : Store} {N K H i j e f : ℕ}

theorem Physical.left (h : Physical s N K H) (hi : Valid K i) (big : N < i) :
    owns s (node s i).left e ↔ owns s i e ∧ e < middle s i := by
  have q := h.junction _ big hi.2
  constructor
  · exact fun v => ⟨(q.left_inside h.toLayout).owns v,v.2.trans_eq q.join⟩
  exact fun v => ⟨q.first.trans_le v.1.1,v.2.trans_eq q.join.symm⟩

theorem Physical.right (h : Physical s N K H) (hi : Valid K i) (big : N < i) :
    owns s (node s i).right e ↔ owns s i e ∧ middle s i ≤ e := by
  have q := h.junction _ big hi.2
  exact ⟨fun v => ⟨(q.right_inside h.toLayout).owns v,v.1⟩,
    fun v => ⟨v.2,v.1.2.trans_eq q.past.symm⟩⟩

theorem Physical.port (h : Physical s N K H) (hi : Valid K i) (big : N < i) (side : Bool) :
    Valid K (Near.port s i side) ∧ ancestor s i (Near.port s i side) ∧ Near.port s i side < i := by
  have q := h.junction i big hi.2
  cases side
  · exact ⟨q.left,q.left_inside h.toLayout,q.left_lt h.toLayout hi⟩
  exact ⟨q.right,q.right_inside h.toLayout,q.right_lt h.toLayout hi⟩

theorem Physical.direction (h : Physical s N K H) (hi : Valid K i) (big : N < i)
    (side : Bool) :
    owns s (Near.port s i side) e ↔
      owns s i e ∧ decide (middle s i ≤ e) = side := by
  cases side
  · simp [Near.port,h.left hi big]
  simp [Near.port,h.right hi big]

theorem Physical.pivot (h : Physical s N K H) (he : Valid N e) (hf : Valid N f) :
    Valid K (Near.pivot s e f) ∧ owns s (Near.pivot s e f) e ∧
    owns s (Near.pivot s e f) f ∧
    ∀ j, Valid K j → owns s j e → owns s j f → ancestor s j (Near.pivot s e f) := by
  have c := h.common _ (h.lift (h.rank e he).1) _ (h.lift (h.rank f hf).1)
  exact ⟨c.valid,(h.owns_leaf he).mpr c.left,(h.owns_leaf hf).mpr c.right,
    fun _ v a b => c.least _ v ((h.owns_leaf he).mp a) ((h.owns_leaf hf).mp b)⟩

theorem Physical.spans (h : Physical s N K H) (he : Valid N e) (hf : Valid N f) (lt : e < f) :
    Spans s N (Near.pivot s e f) e f := by
  let i := Near.pivot s e f
  obtain ⟨hi,a,b,least⟩ := h.pivot he hf
  have big : N < i := by
    by_contra! le
    have eq := (h.leaf i ⟨hi.1,le⟩).2.2
    exact lt.not_ge (Nat.le_of_lt_succ (b.2.trans_eq eq) |>.trans a.1)
  have q := h.junction i big hi.2
  refine ⟨big,(h.left hi big).mpr ⟨a,?_⟩,(h.right hi big).mpr ⟨b,?_⟩⟩
  · by_contra! right
    have anc := least _ q.right ((h.right hi big).mpr ⟨a,right⟩)
      ((h.right hi big).mpr ⟨b,right.trans lt.le⟩)
    exact (q.right_lt h.toLayout hi).ne
      (h.same q.right hi anc (q.right_inside h.toLayout))
  by_contra! left
  have anc := least _ q.left ((h.left hi big).mpr ⟨a,lt.trans left⟩)
    ((h.left hi big).mpr ⟨b,left⟩)
  exact (q.left_lt h.toLayout hi).ne (h.same q.left hi anc (q.left_inside h.toLayout))

theorem Spans.unique (p : Spans s N i e f) (h : Physical s N K H) (hi : Valid K i) :
    pivot s e f = i := by
  obtain ⟨a,l⟩ := (h.left hi p.big).mp p.left
  obtain ⟨b,r⟩ := (h.right hi p.big).mp p.right
  obtain ⟨hp,u,v,least⟩ := h.pivot (h.valid hi a) (h.valid hi b)
  by_contra ne
  rcases h.either hi hp (least _ hi a b) (Ne.symm ne) with left|right
  · exact ((h.left hi p.big).mp (left.owns v)).2.not_ge r
  exact l.not_ge ((h.right hi p.big).mp (right.owns u)).2

end GMP.Near
