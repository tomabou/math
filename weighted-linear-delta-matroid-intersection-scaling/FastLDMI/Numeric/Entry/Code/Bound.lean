import FastLDMI.Numeric.Entry.Code.Carry
import FastLDMI.Numeric.Entry.Code.Sign

/-!
# Quadratic time of building a fresh digit

The constants for one matrix cell and one scalar price are reductions
of the cost expressions of the actual programs. The remaining arithmetic
is the sum of the table loops. In particular the quadratic matrix charge
includes computation of every coefficient and both coordinate changes.
-/

namespace FastLDMI.Numeric.Entry.Code

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] {m i n : ℕ}

/- Unfolding the syntax by congruence avoids normalizing the indexed
recursor on an entire expression in one kernel reduction. -/
open Expr
set_option linter.unusedSimpArgs false
local macro "entry_bound" : tactic =>
  `(tactic| (simp only [First.cell,First.cells,First.route,First.prices,First.price,
    Carry.cell,Carry.price,Carry.positions,Carry.prices,
    Carry.tree,Carry.leafSite,Carry.skeleton,Carry.oriented,
    Carry.moved,Carry.extra,Carry.difference,Carry.store,Carry.before,Carry.high,
    Carry.low,Carry.locate,Carry.full,Carry.expanded,Carry.entries,Carry.row,
    Carry.route,Carry.canopy,Carry.key,indices,point,Scalar.change,Scalar.map,Scalar.read,
    Scalar.unitPair,Scalar.blank,Scalar.block,Scalar.attach,Scalar.arguments,
    Column.change,Column.map,Column.table,
    Expr.bound,Key.bound,Key.full,here,l,r,Expr.get,lookup,eq,dispatch,useLeft,useRight,
    inL,inR,zero,one,minusOne,relabel,signing,carrying,plus,minus,times,sub,test,
    Expr.const]; try rfl))

theorem First.cell_bound (m i : ℕ) : (First.cell (K:=K) m i).bound = 351 := by entry_bound
theorem First.price_bound (m i : ℕ) : (First.price (K:=K) m i).bound = 124 := by entry_bound
theorem Carry.cell_bound (m i : ℕ) : (Carry.cell (K:=K) m i).bound = 1082 := by entry_bound
theorem Carry.price_bound (m i : ℕ) : (Carry.price (K:=K) m i).bound = 2441 := by entry_bound

def firstTreeCost (m t : ℕ) :=
  (4+m*9)+(4+m*5)+(4+m*5)+(4+m*5)+(4+m*5)+(4+m*(4+m*5+4))+(4+t*5)+(4+m*5)+8
def carryTreeCost (t : ℕ) := 5+5+5+5+5+5+(4+t*104)+5+8

theorem first_tree {A : Type} {t : ℕ} (h : 0 < m) :
    (point (K:=K) A (.ix t) h).bound = firstTreeCost m t := by entry_bound

theorem Carry.tree_bound (m i : ℕ) :
    (Carry.tree (K:=K) m i).bound = carryTreeCost (width m i) := by entry_bound

def assembly (m i tree site cell price : ℕ) :=
  let a := indices (width m i) i
  tree + site + a.full (a.full cell) + a.full price + 4

theorem First.bound (K : Type) [Field K] (i : ℕ) (h : 0 < m) :
    (First.program K i h).bound =
      assembly m i (firstTreeCost m (width m i)) (4+i*5) 351 124 := by
  rw [← first_tree (K:=K) (A:=First.Input i K) h,← First.cell_bound (K:=K) m i,
    ← First.price_bound (K:=K) m i]
  rfl

theorem Carry.bound (K : Type) [Field K] (m i : ℕ) :
    (Carry.program K m i).bound =
      assembly m i (carryTreeCost (width m i)) 3 1082 2441 := by
  rw [← Carry.tree_bound (K:=K) m i,← Carry.cell_bound (K:=K) m i,
    ← Carry.price_bound (K:=K) m i]
  rfl

theorem filled (m i w : ℕ) :
    (indices m i).full w = 16 + (m+i+i)*(w+4) := by
  simp only [indices,Key.full]
  ring

theorem assembly_le (pos : 0 < n) (fits : width m i ≤ n)
    {tree site cell price : ℕ}
    (a : tree ≤ 200*n^2) (b : site ≤ 10*n) (c : cell ≤ 3000) (d : price ≤ 3000) :
    assembly m i tree site cell price ≤ 50000*n^2 := by
  have cap : width m i + i + i ≤ 3*n := by unfold width at *; omega
  have k (w : ℕ) (lim : w ≤ 3000) : (indices (width m i) i).full w ≤ 9100*n := by
    rw [filled]
    have := Nat.mul_le_mul cap (Nat.add_le_add_right lim 4)
    omega
  have row := k _ c
  have small := k _ d
  have l : n ≤ n^2 := by
    rw [Nat.pow_two]
    simpa using Nat.mul_le_mul_right n pos
  have big : (indices (width m i) i).full ((indices (width m i) i).full cell) ≤
      28000*n^2 := by
    rw [filled]
    have q := Nat.mul_le_mul cap (show (indices (width m i) i).full cell + 4 ≤ 9110*n by omega)
    rw [show 3*n*(9110*n) = 27330*n^2 by ring] at q
    omega
  simp only [assembly]
  omega

theorem First.time (K : Type) [Field K] (h : 0 < m) (pos : 0 < n)
    (fits : width m i ≤ n) (x : First.Input i K) :
    (First.program K i h).time x ≤ 50000*n^2 := by
  apply ((First.program K i h).time_le x).trans
  rw [First.bound]
  apply assembly_le pos fits _ _ (by decide) (by decide)
  · unfold firstTreeCost
    have le : m ≤ n := by unfold width at fits; omega
    have q := Nat.mul_le_mul le (show 4 + m*5 + 4 ≤ 13*n by omega)
    rw [show n*(13*n) = 13*n^2 by ring] at q
    have l : n ≤ n^2 := by rw [Nat.pow_two]; simpa using Nat.mul_le_mul_right n pos
    omega
  · unfold width at fits
    omega

theorem Carry.time (K : Type) [Field K] (pos : 0 < n)
    (fits : width m i ≤ n) (x : Carry.Input m i K) :
    (Carry.program K m i).time x ≤ 50000*n^2 := by
  apply ((Carry.program K m i).time_le x).trans
  rw [Carry.bound]
  apply assembly_le pos fits _ _ (by decide) (by decide)
  · unfold carryTreeCost
    have l : n ≤ n^2 := by rw [Nat.pow_two]; simpa using Nat.mul_le_mul_right n pos
    omega
  · omega

end FastLDMI.Numeric.Entry.Code
