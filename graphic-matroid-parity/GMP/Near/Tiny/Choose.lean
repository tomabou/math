import GMP.Near.Tiny.Axis

/-!
# Bounded scalar program for the maximal lower bound
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Axis := Shape × ℕ × ℕ × ℕ
abbrev Check := Axis × ℕ × ℕ × ℕ

def axisSize (x : Axis) := radix x.1+x.2.2.1

def advance (x : Check) :=
  improve x.1.2.2.2 x.2.1 (field (radix x.1.1) x.1.2.1 (x.2.1*4+x.1.2.2.1)) x.2.2

theorem axisPoly : Poly axisSize (fun x => x.2.2.1) :=
  (Poly.param _).mono fun _ => Nat.le_add_left _ _

def advanceCode : Code (extended axisSize) advance := by
  let w : Check → ℕ := extended axisSize
  let pos : Code w (fun x => x.2.1*4+x.1.2.2.1) := Code.fixed _ (by fixed_formula)
  let word : Code w (fun x => x.1.2.1) := Code.fixed _ (by fixed_formula)
  let p : Code w (fun x => radix x.1.1) := Code.fixed _ (by fixed_formula)
  exact (word.digit p pos (((Poly.index axisSize).times 4).add axisPoly.extend)).after
    (g := fun z => improve z.1.1.2.2.2 z.1.2.1 z.2 z.1.2.2) (by fixed_formula)

def selectAxis (x : Axis) := choose x.1 x.2.1 x.2.2.1 x.2.2.2

def chooseCode : Code axisSize selectAxis := by
  let len : Code axisSize (fun x => x.1.2) := Code.fixed _ (by fixed_formula)
  let start : Code axisSize (fun _ => ((0,0) : ℕ × ℕ)) := Code.fixed _ (by fixed_formula)
  have bound : Poly axisSize (fun x => x.1.2) :=
    cutPoly.change Prod.fst (fun _ => Nat.le_add_right _ _)
  refine ((len.indexed bound start advanceCode).map (g := Prod.snd) (by fixed_formula)).cast ?_
  intro x
  simp only [selectAxis,choose,peak,slot,advance,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_cancel]

end GMP.Near.Tiny
