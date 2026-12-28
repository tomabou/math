import GMP.Panels.AncestryTree
import GMP.Structures.Auto

/-!
# Frozen input and ancestry chart layouts

A positive cut is identified independently of its bud except at
maximal cuts. The first field of a row describes the raw position
with the same numeric name, if it exists. The other fields refer
to the cut itself. The artificial tree has indices 0, the positive
cut and padding indices below 2N, and the raw indices 2N through 3N−1.
-/

namespace GMP.Panels.Ancestry

open GMP.Cost

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Table := Array Row
abbrev Input := ℕ × Table
abbrev CutAt := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev RawAt := ℕ × ℕ × ℕ
abbrev Charts := Array CutAt × Array RawAt

namespace Row

abbrev smallest (r : Row) := r.1
abbrev tip (r : Row) := r.2.1
abbrev base (r : Row) := r.2.2.1
abbrev bud (r : Row) := r.2.2.2.1
abbrev parent (r : Row) := r.2.2.2.2

def blank : Row := (0,0,0,0,0)

end Row

namespace CutAt

abbrev base (r : CutAt) := r.1
abbrev parent (r : CutAt) := r.2.1
abbrev owner (r : CutAt) := r.2.2.1
abbrev start (r : CutAt) := r.2.2.2.1
abbrev stop (r : CutAt) := r.2.2.2.2

def blank : CutAt := (0,0,0,0,0)

end CutAt

namespace RawAt

abbrev smallest (r : RawAt) := r.1
abbrev owner (r : RawAt) := r.2.1
abbrev rank (r : RawAt) := r.2.2

def blank : RawAt := (0,0,0)

end RawAt

def row (d : Input) (i : ℕ) := d.2[i]?.getD Row.blank
def cut (c : Charts) (i : ℕ) := c.1[i]?.getD CutAt.blank
def raw (c : Charts) (i : ℕ) := c.2[i]?.getD RawAt.blank

def parent (d : Input) (i : ℕ) :=
  if i < 2*d.1 then (row d i).parent else (row d (i-2*d.1)).smallest

def parentAt (z : Input × ℕ) : Run ℕ :=
  let x := z.2
  let d := z.1
  Cost.bind (Cost.mul 2 d.1) fun bound =>
  branch (Cost.lt x bound)
    (fun _ => Cost.bind (Cost.read d.2 x Row.blank) fun m => ret m.parent)
    (fun _ =>
      Cost.bind (Cost.sub x bound) fun j =>
      Cost.bind (Cost.read d.2 j Row.blank) fun m => ret m.smallest)

theorem parentAt_expr {F : Type} [Field F] [DecidableEq F] :
    Expr F parentAt := by certify_cost

theorem parentAt_eq (d : Input) (i : ℕ) :
    parentAt (d,i) = (parent d i,if i < 2*d.1 then 6 else 8) := by
  by_cases e : i < 2*d.1 <;>
    simp [parentAt,Cost.bind,Cost.read,Cost.mul,Cost.sub,Cost.lt,branch,ret,parent,row,e]

structure Fits (d : Input) where
  pos : 0 < d.1
  size : d.2.size = 2*d.1
  fixed : (row d 0).parent = 0
  cutParent : ∀ x < 2*d.1, (row d x).parent < 2*d.1
  rawParent : ∀ x < d.1, (row d x).smallest < 2*d.1
  depth : ℕ → ℕ
  bound : ℕ
  finite : ∀ x < 2*d.1, depth x ≤ bound
  older : ∀ x, 0 < x → x < 2*d.1 → depth (row d x).parent < depth x

variable {d : Input}

def Fits.tree (ok : Fits d) : Tree where
  size := 3*d.1
  parent := parent d
  root := by have := ok.pos; omega
  fixed := by
    rw [parent,ite_eq_left (by have := ok.pos; omega)]
    exact ok.fixed
  bounded := by
    intro x hx
    unfold parent
    split
    next e => exact (ok.cutParent _ e).trans_le (by omega)
    · exact (ok.rawParent _ (by omega)).trans_le (by omega)
  rank := fun x => if x < 2*d.1 then ok.depth x else ok.bound+1
  decreases := by
    intro x hx valid
    dsimp only [parent]
    split
    next e =>
      rw [ite_eq_left (ok.cutParent _ e)]
      exact ok.older _ hx e
    next e =>
      have h := ok.rawParent (x-2*d.1) (by omega)
      rw [ite_eq_left h]
      exact Nat.lt_succ_of_le (ok.finite _ h)
  height := ok.bound+1
  within := by
    intro x _
    split
    next h => exact (ok.finite _ h).trans (Nat.le_succ _)
    · exact le_rfl

end GMP.Panels.Ancestry
