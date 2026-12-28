import GMP.Ownership.Labels

/-!
# Layouts of live data

The types of Code are Lean types. Here a layout records their intended
decomposition into products, arrays and scalar fields explicitly. The
relation below also checks each occupied row of every nested array.
Unrecorded scalar fields can use the empty annotation.
-/

namespace GMP.Execution.Ownership

open Bundle ScalarTrace

variable {F X Y : Type}

def Blank (u : Bundle) : Prop := ∀ j, count j u = 0

theorem blank_empty : Blank .empty := fun _ => rfl

def Paired : Bundle → Prop
  | .header .. => False
  | _ => True

theorem Blank.paired {u : Bundle} (h : Blank u) : Paired u := by
  cases u with
  | empty | pair => exact trivial
  | header i r =>
    have c := h i
    simp [count] at c

theorem Blank.split {u : Bundle} : Blank u ↔ Blank u.left ∧ Blank u.right := by
  constructor
  · intro h
    constructor
    · intro j
      have := h j
      have := split_count j u
      omega
    intro j
    have := h j
    have := split_count j u
    omega
  intro h j
  rw [← split_count,h.1,h.2]

theorem row_empty (j : ℕ) : row j .empty = .empty := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

/-- Every present cell has the appropriate annotation and every
unoccupied address has no stored tag. -/
structure Rows (P : X → Bundle → Prop) (a : Array X) (r : Bundle) : Prop where
  cell : ∀ i, ∀ h : i < a.size, P a[i] (row i r)
  past : ∀ i, a.size ≤ i → row i r = .empty

inductive Layout (F : Type) : Type → Type 1 where
  | unit : Layout F Unit
  | index : Layout F ℕ
  | bit : Layout F Bool
  | field : Layout F F
  | pair {X Y : Type} : Layout F X → Layout F Y → Layout F (X × Y)
  | sparse : Layout F Cost.Sparse
  | table {X : Type} : Layout F X → Layout F (Array X)

namespace Layout

def Fits {X : Type} : Layout F X → X → Bundle → Prop
  | .unit, _, u => Blank u
  | .index, _, u => Blank u
  | .bit, _, u => Blank u
  | .field, _, u => Blank u
  | .pair p q, x, u => Paired u ∧ Fits p x.1 u.left ∧ Fits q x.2 u.right
  | .sparse, _, u => ∃ k, u = .header k .empty
  | .table p, a, u => ∃ k r, u = .header k r ∧ Rows (Fits p) a r

variable {p : Layout F X} {q : Layout F Y} {x : X} {y : Y} {l r : Bundle}

theorem Fits.pair (a : Fits p x l) (b : Fits q y r) :
    Fits (.pair p q) (x,y) (.pair l r) := ⟨trivial,a,b⟩

theorem Fits.left {z : X × Y} (a : Fits (.pair p q) z l) : Fits p z.1 l.left :=
  a.2.1

theorem Fits.right {z : X × Y} (a : Fits (.pair p q) z l) : Fits q z.2 l.right :=
  a.2.2

def plain {X : Type} : Format F false X → Layout F X
  | .unit => .unit
  | .index => .index
  | .bit => .bit
  | .field => .field
  | .pair a b => .pair (plain a) (plain b)

theorem plain_iff {X : Type} (d : Format F false X) :
    ∀ (x : X) (u : Bundle), Fits (plain d) x u ↔ Blank u := by
  match d with
  | .unit | .index | .bit | .field => intro x u; simp [plain,Fits]
  | .pair a b =>
    intro x u
    rw [plain,Fits,plain_iff a,plain_iff b,← Blank.split]
    exact ⟨And.right,fun h => ⟨h.paired,h⟩⟩

theorem plain_clear (d : Format F false X) (x : X) :
    Fits (plain d) x (clear d) :=
  (plain_iff _ _ _).mpr (clear_count _)

theorem blank_rows (d : Format F false X) (a : Array X) :
    Rows (Fits (plain d)) a .empty := by
  refine ⟨fun i _ => ?_,fun i _ => row_empty i⟩
  rw [row_empty,plain_iff]
  exact blank_empty

theorem fresh_plain (d : Format F false X) (a : Array X) (k : ℕ) :
    Fits (.table (plain d)) a (.header k .empty) :=
  ⟨k,.empty,rfl,blank_rows d a⟩

theorem fresh_empty (p : Layout F X) (k : ℕ) :
    Fits (.table p) #[] (.header k .empty) :=
  ⟨k,.empty,rfl,fun i h => by simp at h,fun i _ => row_empty i⟩

/-- A scalar store keeps every owner and every row position. -/
theorem plain_update {a b : Array X} (d : Format F false X)
    (old : Fits (.table (plain d)) a l) (e : b.size = a.size) :
    Fits (.table (plain d)) b l := by
  obtain ⟨k,r,h,t⟩ := old
  refine ⟨k,r,h,fun i hi => ?_,fun i hi => t.past _ (e ▸ hi)⟩
  exact (plain_iff _ _ _).mpr ((plain_iff _ _ _).mp (t.cell i (e ▸ hi)))

end Layout

end GMP.Execution.Ownership
