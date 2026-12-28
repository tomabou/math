import GMP.Execution.Factors

/-!
# Scalar access to fixed records

A format is a compile-time tree with a scalar or one owned reference
at each leaf. Readable records contain no references. A product access
visits the left fields followed by the right fields. Assembling the
returned tuple is a structural operation.
-/

namespace GMP.Execution.ScalarTrace

open GMP.Cost

variable {F X Y : Type} {b : Bool}

/-- The flag permits a transfer of owned references. -/
inductive Format (F : Type) : Bool → Type → Type 1
  | unit {b : Bool} : Format F b Unit
  | index {b : Bool} : Format F b ℕ
  | bit {b : Bool} : Format F b Bool
  | field {b : Bool} : Format F b F
  | pair {b : Bool} {X Y : Type} : Format F b X → Format F b Y → Format F b (X × Y)
  | sparse : Format F true Sparse
  | table {X : Type} : Cell F X → Format F true (Array X)

theorem readable (h : Scalar F X) (b : Bool) : Nonempty (Format F b X) := by
  induction h with
  | unit => exact ⟨.unit⟩
  | index => exact ⟨.index⟩
  | bit => exact ⟨.bit⟩
  | field => exact ⟨.field⟩
  | pair _ _ l r =>
    obtain ⟨u⟩ := l
    obtain ⟨v⟩ := r
    exact ⟨.pair u v⟩

theorem movable (h : Cell F X) : Nonempty (Format F true X) := by
  induction h with
  | scalar d => exact readable d true
  | sparse => exact ⟨.sparse⟩
  | ref d _ => exact ⟨.table d⟩
  | pair _ _ l r =>
    obtain ⟨u⟩ := l
    obtain ⟨v⟩ := r
    exact ⟨.pair u v⟩

namespace Format

theorem cell (r : Format F b X) : Cell F X := by
  induction r with
  | unit => exact .scalar .unit
  | index => exact .scalar .index
  | bit => exact .scalar .bit
  | field => exact .scalar .field
  | pair _ _ l t => exact .pair l t
  | sparse => exact .sparse
  | table c => exact .ref c

private theorem typed (r : Format F b X) (e : b = false) : Scalar F X := by
  induction r with
  | unit => exact .unit
  | index => exact .index
  | bit => exact .bit
  | field => exact .field
  | pair _ _ l t => exact .pair (l e) (t e)
  | sparse | table => contradiction

theorem scalar (r : Format F false X) : Scalar F X := r.typed rfl

def width {b : Bool} {X : Type} : Format F b X → ℕ
  | .pair s t => width s + width t
  | .sparse => 3
  | _ => 1

theorem positive (r : Format F b X) : 0 < r.width := by
  induction r with
  | pair _ _ l _ => exact Nat.add_pos_left l _
  | sparse => exact Nat.succ_pos 2
  | _ => exact Nat.one_pos

/-- A dense array moves by its index. For an owned sparse array
move the base index, capacity and occupied count, in that order.
Only these three indices are needed to resume a sparse access. -/
def access (e : Event) {b : Bool} {X : Type} : Format F b X → X → Log X
  | .pair s t, x =>
    let left := access e s x.1
    let right := access e t x.2
    ((left.1,right.1), left.2 ++ right.2)
  | .unit, x => op e x
  | .index, x => op e x
  | .bit, x => op e x
  | .field, x => op e x
  | .sparse, x => (x,[e,e,e])
  | .table _, x => op e x

theorem access_eq (r : Format F b X) (e : Event) (x : X) :
    r.access e x = (x,List.replicate r.width e) := by
  induction r with
  | pair s t l h =>
    rw [access,width,l,h,List.replicate_add]
  | _ => rfl

end Format

end GMP.Execution.ScalarTrace

/-!
# Record accesses expanded into scalar events

Initialization pays for every field of every row. Appending writes
one record, and exchanging a record reads the old fields before
writing the new ones. On an invalid exchange neither record moves.
-/

namespace GMP.Execution.ScalarTrace

variable {F X Y : Type}

def fillCells (d : Format F false Y) (v : Y) : ℕ → Log (Array Y)
  | 0 => (#[],[.guard])
  | n+1 =>
    let z := fillCells d v n
    let y := d.access .store v
    (z.1.push y.1,.guard :: (y.2 ++ .arithmetic :: z.2))

def set (d : Format F false Y) (a : Array Y) (i : ℕ) (v : Y) : Log (Array Y) :=
  let y := d.access .store v
  (a.setIfInBounds i y.1,y.2)

def extend (d : Format F true Y) (x : Array Y × Y) : Log (Array Y) :=
  let y := d.access .store x.2
  (x.1.push y.1,.load :: (y.2 ++ [.arithmetic,.store]))

def replace (d : Format F true Y) (x : ℕ × Array Y × Y) : Log (Array Y × Y) :=
  if h : x.1 < x.2.1.size then
    let a := d.access .load x.2.1[x.1]
    let b := d.access .store x.2.2
    ((x.2.1.set x.1 b.1 h,a.1),.load :: .compare :: .guard :: (a.2 ++ b.2))
  else (x.2,[.load,.compare,.guard])

theorem read_le (d : Format F false Y) (x : Y) :
    Between d.width (op .load x) (d.access .load x) := by
  rw [Format.access_eq]
  exact ⟨rfl,.loads d.positive le_rfl⟩

theorem set_le (d : Format F false Y) (a : Array Y) (i : ℕ) (v : Y) :
    Between d.width (op .store (a.setIfInBounds i v)) (set d a i v) := by
  rw [set,Format.access_eq]
  exact ⟨rfl,.stores d.positive le_rfl⟩

theorem fillCells_le (d : Format F false Y) (v : Y) (n : ℕ) :
    Between d.width (fill v n) (fillCells d v n) := by
  have pos : 1 ≤ d.width := d.positive
  induction n with
  | zero => exact ⟨rfl,.keep pos _⟩
  | succ n ih =>
    obtain ⟨out,events⟩ := ih
    simp only [fillCells,fill,Format.access_eq,out]
    have store : Expands d.width [.store] (List.replicate d.width .store) :=
      .stores d.positive le_rfl
    exact ⟨rfl,.cons .guard pos (store.append (.cons .arithmetic pos events))⟩

theorem extend_same (d : Format F true Y) : Same append (extend d) := by
  have pos : 1 ≤ d.width := d.positive
  refine ⟨d.width,pos,?_⟩
  intro x
  rw [extend,Format.access_eq]
  have store : Expands d.width [.store] (List.replicate d.width .store) :=
    .stores d.positive le_rfl
  exact ⟨rfl,.cons .load pos (store.append (.keep pos [.arithmetic,.store]))⟩

theorem replace_same (d : Format F true Y) : Same exchange (replace d) := by
  have pos : 1 ≤ d.width := d.positive
  refine ⟨d.width,pos,?_⟩
  intro x
  simp only [replace,exchange,Format.access_eq]
  split
  · have both := (Expands.loads d.positive le_rfl).append (.stores d.positive le_rfl)
    exact ⟨rfl,.cons .load pos (.cons .compare pos (.cons .guard pos both))⟩
  exact ⟨rfl,.keep pos _⟩

end GMP.Execution.ScalarTrace
