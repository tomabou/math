import GMP.Time.Search.AddSound

/-!
# Numeric token addresses for the cut forest

The first N positions are raw slots with zero reserved. Creation
number i receives slot N+i. A port is therefore one scalar independent
of whether the currently exposed part is a leaf or a previous wall.
-/

namespace GMP.Search.Cuts

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input

variable {n m i j : ℕ} {x y : Node n m} {f : Family (Node n m)}
  {p q : Token (Node n m)} {t : State (Node n m) Bit}

def slot : Token (Node n m) → ℕ
  | .raw x => num x
  | .wall i => Tree.capacity n m+i

def address (p : Option (Token (Node n m))) := (p.map slot).getD 0

def wallId (n m : ℕ) (i : Option ℕ) := (i.map (Tree.capacity n m + ·)).getD 0

theorem N_pos (n m : ℕ) : 0 < Tree.capacity n m := by simp [Tree.capacity]

theorem slot_raw (x : Node n m) : slot (.raw x) = num x := rfl
theorem slot_wall (i : ℕ) : slot (n := n) (m := m) (.wall i) = Tree.capacity n m + i := rfl

theorem slot_pos (p : Token (Node n m)) : 0 < slot p := by
  cases p with
  | raw x => exact positive x
  | wall i => exact Nat.add_pos_left (N_pos n m) i

theorem slot_inj : Function.Injective (@slot n m) := by
  rintro (x|i) (y|j) h
  · exact congrArg Token.raw (Names.injective h)
  · rw [slot_raw,slot_wall] at h; have := bound x; omega
  · rw [slot_raw,slot_wall] at h; have := bound y; omega
  exact congrArg Token.wall (Nat.add_left_cancel h)

theorem slot_limit (h : f.size < Tree.capacity n m) (on : f.active p) :
    slot p < 2*Tree.capacity n m := by
  cases p with
  | raw x =>
    rw [slot_raw]
    have := bound x
    omega
  | wall i =>
    change i < f.size at on
    rw [slot_wall]
    omega

theorem address_eq (p : Token (Node n m)) (u : Option (Token (Node n m))) :
    slot p = address u ↔ u = some p := by
  cases u with
  | none => simp [address,(slot_pos p).ne']
  | some v => simp [address,slot_inj.eq_iff,eq_comm]

theorem slot_at (p : Token (Node n m)) (x : Node n m) :
    slot p = num x ↔ p = .raw x := by rw [← slot_raw,slot_inj.eq_iff]

theorem label_room (n m : ℕ) (t : State (Node n m) Bit) :
    (Routes.labels t).card < Tree.capacity n m := by
  have h := Finset.card_le_univ (Routes.labels t)
  rw [width] at h
  unfold Tree.capacity
  omega

abbrev Header := ℕ × ℕ × ℕ
abbrev Book := (ℕ × ℕ) × Array ℕ × Array ℕ × Array Header

def header (u : Wall (Node n m)) : Header := (num u.bud,num u.tip,u.round)

namespace Book

abbrev dim (q : Book) := q.1.1
abbrev count (q : Book) := q.1.2
abbrev ports (q : Book) := q.2.1
abbrev links (q : Book) := q.2.2.1
abbrev rows (q : Book) := q.2.2.2

def port (q : Book) (i : ℕ) := Union.elt q.ports i
def link (q : Book) (i : ℕ) := Union.elt q.links i
def row (q : Book) (i : ℕ) := q.rows[i]?.getD (0,0,0)

structure Stores (q : Book) (f : Family (Node n m)) : Prop where
  dimension : q.dim = Tree.capacity n m
  length : q.count = f.size
  psize : q.ports.size = Tree.capacity n m
  lsize : q.links.size = 2*Tree.capacity n m
  rsize : q.rows.size = 2*Tree.capacity n m
  top : ∀ x, q.port (num x) = address (f.port x)
  heads : ∀ i < f.size, q.row (Tree.capacity n m+i) = header (f.row i)
  parents : ∀ p, f.active p → q.link (slot p) = wallId n m (f.parent p)
  rest : ∀ i, f.size ≤ i → i < Tree.capacity n m → q.link (Tree.capacity n m+i) = 0

structure Holds (q : Book) (t : State (Node n m) Bit) (f : Family (Node n m)) : Prop where
  stores : q.Stores f
  sound : f.Sound t
  room : f.size ≤ (Routes.labels t).card

theorem Holds.bound {q : Book} (h : q.Holds t f) :
    f.size < Tree.capacity n m := h.room.trans_lt (label_room _ _ _)

end Book
end GMP.Search.Cuts
