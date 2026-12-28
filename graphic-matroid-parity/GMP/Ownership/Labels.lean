import GMP.Execution.Code

/-!
# Ownership of a working tuple

The tags here are ghost names. A dense or sparse header has a name and
the cells that it owns. Only cells with owned fields need tags. A pair
has a left and a right bundle. Repeated pairing also represents a row
sequence, with all unrecorded entries empty. The definitions are total,
even on irrelevant or excessively labelled inputs.

Only occurrences of a given name are counted. In particular, two fresh
arrays with equal contents have different names.
-/

namespace GMP.Execution.Ownership

open ScalarTrace

inductive Bundle where
  | empty
  | pair (left right : Bundle)
  | header (label : ℕ) (rows : Bundle)

namespace Bundle

def count (j : ℕ) : Bundle → ℕ
  | .empty => 0
  | .pair u v => count j u + count j v
  | .header i a => (if i = j then 1 else 0) + count j a

def left : Bundle → Bundle
  | .pair u _ => u
  | s => s

def right : Bundle → Bundle
  | .pair _ v => v
  | _ => .empty

theorem split_count (j : ℕ) (u : Bundle) :
    count j u.left + count j u.right = count j u := by
  cases u <;> rfl

def row : ℕ → Bundle → Bundle
  | 0, r => r.left
  | i+1, r => row i r.right

/-- A proof-level description of exchanging one row. -/
def change : ℕ → Bundle → Bundle → Bundle
  | 0, rows, v => .pair v rows.right
  | i+1, rows, v => .pair rows.left (change i rows.right v)

theorem row_change (i j : ℕ) (r v : Bundle) :
    row j (change i r v) = if j = i then v else row j r := by
  induction i generalizing r j with
  | zero => cases j <;> simp [change,row,left,right]
  | succ i ih =>
    cases j with
    | zero => simp [row,change,left]
    | succ j => simp only [row,change,right,ih,Nat.succ.injEq]

theorem change_count (k i : ℕ) (r v : Bundle) :
    count k (change i r v) + count k (row i r) = count k r + count k v := by
  induction i generalizing r with
  | zero =>
    have := split_count k r
    rw [change,count,row]
    omega
  | succ i ih =>
    have := split_count k r
    have h := ih r.right
    rw [change,count,row]
    omega

/-- On a hit the input row enters the buffer and the old row leaves.
On a miss the owner and the supplied replacement both stay in place. -/
def exchange (i n : ℕ) : Bundle → Bundle → Bundle
  | .header k r, v =>
    if i < n then .pair (.header k (change i r v)) (row i r)
    else .pair (.header k r) v
  | u, v => .pair u v

theorem exchange_count (j i n : ℕ) (u v : Bundle) :
    count j (exchange i n u v) = count j u + count j v := by
  cases u with
  | empty | pair => rfl
  | header k r =>
    rw [exchange]
    split
    · simp only [count]
      have := change_count j i r v
      omega
    rfl

/-- Given n initial cells, the new row has index n. -/
def append (n : ℕ) : Bundle → Bundle → Bundle
  | .header k r, v => .header k (change n r v)
  | u, v => .pair u v

theorem append_count (j n : ℕ) (u v : Bundle) :
    count j (append n u v) ≤ count j u + count j v := by
  cases u with
  | empty | pair => exact le_rfl
  | header k r =>
    simp only [append,count]
    have := change_count j n r v
    omega

theorem append_exact (j n k : ℕ) (r v : Bundle) (unused : row n r = .empty) :
    count j (append n (.header k r) v) = count j (.header k r) + count j v := by
  have h := change_count j n r v
  rw [unused,count] at h
  simp only [append,count]
  omega

end Bundle

variable {F X Y : Type}

/-- A read-only result has no owners. This argument recurses through
every product field. There are no table or sparse cases. -/
def clear {X : Type} : Format F false X → Bundle
  | .pair p q => .pair (clear p) (clear q)
  | .unit | .index | .bit | .field => .empty

theorem clear_count {X : Type} (d : Format F false X) (i : ℕ) : Bundle.count i (clear d) = 0 := by
  match d with
  | .pair p q => rw [clear,Bundle.count,clear_count p,clear_count q,Nat.add_zero]
  | .unit | .index | .bit | .field => simp [clear, Bundle.count]

/-- Route the persistent names. Neither a saved observation nor a taken
observation transfers a name, since both require a readable format. -/
def route {X Y : Type} : Transfer F X Y → Bundle → Bundle
  | .arg, u => u
  | .save d _, u => .pair u (clear d)
  | .take d _, _ => clear d
  | .fst, u => u.left
  | .snd, u => u.right
  | .swap, u => .pair u.right u.left
  | .assoc, u => .pair u.left.left (.pair u.left.right u.right)
  | .unassoc, u => .pair (.pair u.left u.right.left) u.right.right
  | .split p q, u => .pair (route p u.left) (route q u.right)
  | .comp p q, u => route q (route p u)

open Bundle

theorem route_count (p : Transfer F X Y) (j : ℕ) (a : Bundle) :
    count j (route p a) ≤ count j a := by
  have e := split_count j a
  induction p generalizing a with
  | arg => exact le_rfl
  | save _ _ => rw [route,count,clear_count,Nat.add_zero]
  | take _ _ =>
    rw [route,clear_count]
    exact Nat.zero_le _
  | fst => rw [route]; omega
  | snd => rw [route]; omega
  | swap => rw [route,count]; omega
  | assoc =>
    have h := split_count j a.left
    rw [route,count,count]
    omega
  | unassoc =>
    have h := split_count j a.right
    rw [route,count,count]
    omega
  | split p q hp hq =>
    rw [route,count]
    exact (Nat.add_le_add (hp a.left (split_count j _))
      (hq a.right (split_count j _))).trans_eq e
  | comp p q hp hq =>
    rw [route]
    exact (hq _ (split_count j _)).trans (hp a e)

end GMP.Execution.Ownership
