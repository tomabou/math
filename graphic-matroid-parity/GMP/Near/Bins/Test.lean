import GMP.Near.Bins.Cross

/-!
# A fixed scalar test for one part
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Probe := Basis × ℕ × ℕ × ℕ
abbrev Position := Basis × ℕ × ℕ

def pickOriginal (v : Position) :=
  let a := v.1.2.2
  let t := v.2.1
  let i := v.2.2
  if t = 0 then load a.1.1 i
  else if t = 1 then load a.2.1.1 i
  else if t = 2 then load a.2.2.1.1 i
  else load a.2.2.2.1 i

def atRank (v : Position) :=
  let i := pickOriginal v
  value v.1.1 v.2.1 i

def test (x : Probe × ℕ) :=
  let s := x.1.1.1
  let a := x.1.1.2
  let u := x.1.2.1
  let t := x.1.2.2.1
  let d := x.1.2.2.2
  let k := x.2
  let l := lower s a u k
  let r := upper s a u k
  let last := r-1
  decide (l < r) && decide (atRank (x.1.1,t,l) < d) && decide (d ≤ atRank (x.1.1,t,last))

def select (v : Probe × ℕ × ℕ) :=
  if test (v.1,v.2.1) then v.2.1+1 else v.2.2

def Splits (v : Probe) (k : ℕ) :=
  Split v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2 k

def pickFormula : Formula Bit pickOriginal := by fixed_formula

def atFormula : Formula Bit atRank := by fixed_formula [pickFormula]

def testFormula : Formula Bit test := by fixed_formula [atFormula]

def selectFormula : Formula Bit select := by fixed_formula [testFormula]

theorem pick_eq (a : Basis) (t i : ℕ) : pickOriginal (a,t,i) = original a.2 t i := by
  simp only [pickOriginal,original,axis]
  split_ifs <;> rfl

theorem at_eq (a : Basis) (t i : ℕ) : atRank (a,t,i) = coordinate a.1 a.2 t i := by
  rw [atRank,pick_eq]
  rfl

theorem test_eq (v : Probe) (i : ℕ) : test (v,i) = true ↔ Splits v i := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,at_eq,Splits,Split,and_assoc]

theorem select_eq (v : Probe) (i k : ℕ) :
    select (v,i,k) = if test (v,i) then i+1 else k := rfl

end GMP.Near.Bins
