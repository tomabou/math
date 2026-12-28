import GMP.Near.Tiny.Pipeline

/-!
# The thirty-two point–threshold comparisons
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

def parity (f : ℕ → Bool) :=
  sweep (fun i b => if f i then !b else b) false

def rawTest (x : Task) (i : ℕ) :=
  decide (component x.1 x.2.1.1 x.2.2 (i%4) < field (radix x.1) x.2.1.2.2.1 i)

def raw (x : Task) := parity (rawTest x) 32

abbrev BitScan := Task × ℕ × Bool

def rawStep (z : BitScan) :=
  if rawTest z.1 z.2.1 then !z.2.2 else z.2.2

def rawStepCode : Code (extended taskSize) rawStep := by
  let w : BitScan → ℕ := extended taskSize
  let i : Code w (fun z => z.2.1) := Code.fixed _ (by fixed_formula)
  let pos : Code w (fun z => z.1.2.2*5+z.2.1%4) := Code.fixed _ (by fixed_formula)
  let p : Code w (fun z => radix z.1.1) := Code.fixed _ (by fixed_formula)
  let state : Code w (fun z => z.1.2.1.1) := Code.fixed _ (by fixed_formula)
  let vec : Code w (fun z => z.1.2.1.2.2.1) := Code.fixed _ (by fixed_formula)
  have h : Poly w (fun z => z.1.2.2*5+z.2.1%4) :=
    (((indexPoly.extend).times 5).plus 4).mono fun _ => Nat.add_le_add_left
      (Nat.le_of_lt (Nat.mod_lt _ (by decide))) _
  let a := state.digit p pos h
  let b := vec.digit p i (Poly.index taskSize)
  exact (a.both b).after
    (g := fun y => if decide (y.2.1 < y.2.2) then !y.1.2.2 else y.1.2.2) (by fixed_formula)

def rawCode : Code taskSize raw :=
  (Code.number _ 32).indexed (Poly.const _ _) (Code.fixed _ (f := fun _ => false) (by fixed_formula)) rawStepCode

end GMP.Near.Tiny
