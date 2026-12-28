import GMP.Near.Micro.Strings

/-!
# Enumerating compact predecessor tests

For a list of maximum length A, each selected key is strictly
below the radix 2^(A+1). The extra top bit allows a threshold
equal to the next power after the largest key. The length is
part of the address, so empty lists are covered.
-/

namespace GMP.Near.Micro.Guide

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Queries.Digit

abbrev Spec := ℕ × ℕ × ℕ
abbrev Address := Spec × ℕ
abbrev Lookup := Spec × Array ℕ

def header (a : ℕ) : Spec := (a,2^(a+1),(2^(a+1))^a)
def headerCode : Code id header := by
  let u : Code id id := Code.fixed _ (by fixed_formula)
  let p := (Code.number id 2).pow (u.add (Code.number id 1)) ((Poly.param id).plus 1)
  exact u.both (p.both (p.pow u (Poly.param id)))

def width (s : Spec) := s.1
def capacity (s : Spec) := (s.1+1)*s.2.2*s.2.1
def location (s : Spec) (a k t : ℕ) := (a*s.2.2+k)*s.2.1+t
def word (z : Address) := z.2/z.1.2.1%z.1.2.2
def query (z : Address) := z.2%z.1.2.1
def count (z : Address) := z.2/z.1.2.1/z.1.2.2%(z.1.1+1)
def size (z : Address) := z.1.1

def test (z : Address) :=
  tally (count z) (field z.1.2.1 (word z)) (query z)

def countCode : Code size count := Code.fixed _ (by fixed_formula)
theorem count_poly : Poly size count :=
  (Poly.param size).mono (fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

abbrev Iter := Address × ℕ × ℕ

def stage (z : Iter) :=
  if field z.1.1.2.1 (word z.1) z.2.1 < query z.1 then z.2.1+1 else z.2.2

def stageCode : Code (extended size) stage := by
  let w : Iter → ℕ := extended size
  let j : Code w (fun z => z.2.1) := Code.fixed _ (by fixed_formula)
  let v : Code w (fun z => word z.1) := Code.fixed _ (by fixed_formula)
  let r : Code w (fun z => z.1.1.2.1) := Code.fixed _ (by fixed_formula)
  exact (v.digit r j (Poly.index size)).after
    (g := fun z => if z.2 < query z.1.1 then z.1.2.1+1 else z.1.2.2) (by fixed_formula)

def testCode : Code size test :=
  countCode.indexed count_poly (Code.number _ 0) stageCode

def amount : Code width capacity := Code.fixed _ (by fixed_formula)

def generate := Fixed.stage headerCode.run (fun y => enumerate 0 amount testCode y.2)

theorem checkedGenerate : Checked Bit (fun z => keep z (generate z)) :=
  Fixed.checkedStage headerCode.checked (checkedRight (checkedEnumerate .index 0 amount testCode))

structure Built (a : ℕ) (g : Lookup) : Prop where
  header : g.1 = Guide.header a
  table : Micro.Table (capacity (Guide.header a)) (fun i => test (Guide.header a,i)) g.2

end GMP.Near.Micro.Guide
