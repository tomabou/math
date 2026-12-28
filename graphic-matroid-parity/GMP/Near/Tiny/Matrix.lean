import GMP.Near.Tiny.Initial

/-!
# Constant-cost query threshold matrix

The columns are input coordinates, padded to eight. There are
four independent lists of row coordinates, one for each axis.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev MatrixInput := (Shape × Short.Search) × ℕ × Bool × Short.Columns

def seekColumn (x : MatrixInput) (i : ℕ) :=
  let j := i/4
  (i%4,limit x.2.2.1 (col x.2.2.2 j))

def boundary (k : ℕ) (x : MatrixInput) (i : ℕ) :=
  Short.answer k (x.1.2,x.2.1,seekColumn x i)

def matrix (k : ℕ) (x : MatrixInput) := Micro.encode (radix x.1.1) (boundary k x) 32

def seekFormula : Formula Bit (fun z : MatrixInput × ℕ => seekColumn z.1 z.2) := by fixed_formula

def boundaryFormula (k : ℕ) :
    Formula Bit (fun z : MatrixInput × ℕ => boundary k z.1 z.2) :=
  seekFormula.save (Formula.focus (h := fun z : (MatrixInput × ℕ) × ℕ × ℕ =>
    (z.1.1.1.2,z.1.1.2.1,z.2)) (by certify_cost) (Short.answerFormula k))

def matrixFormula (k : ℕ) : Formula Bit (matrix k) :=
  wordFormula (X := MatrixInput) (p := fun z => radix z.1.1) (v := boundary k)
    (by fixed_formula) (boundaryFormula k) 32

structure Matrix (d : Shape) (L : Short.Library) (u : ℕ) (rev : Bool)
    (c : Short.Columns) (m : ℕ) : Prop where
  width : m < tests d
  seek : ∀ j < 8, ∀ t < 4,
    Boundary (Short.extent L u) (Short.key L u t) (limit rev (col c j))
      (field (radix d) m (j*4+t))

variable {s k u i : ℕ} {d : Shape} {y : Bins.Feed} {z : Bins.Depot} {w : Short.Search}
    {L : Short.Library} {rev : Bool} {c : Short.Columns} {q : Packet}

theorem boundary_lt (h : Short.Indexed s k d.1 y z w) (hu : u < Bins.owners (Bins.file z))
    (i : ℕ) : boundary k ((d,w),u,rev,c) i < radix d := by
  have le := ((h.seek hu (show i%4 < 4 by omega) (limit rev (col c (i/4)))).le).trans
    (h.chart.bound hu)
  exact le.trans_lt (by unfold radix; omega)

theorem matrix_spec (h : Short.Indexed s k d.1 y z w) (hu : u < Bins.owners (Bins.file z))
    (rev : Bool) (c : Short.Columns) :
    Matrix d w.1.2 u rev c (matrix k ((d,w),u,rev,c)) := by
  have fit : ∀ i < 32, boundary k ((d,w),u,rev,c) i < radix d :=
    fun i _ => boundary_lt h hu i
  refine ⟨encode_lt (pos _) fit,?_⟩
  intro j hj t ht
  rw [matrix,field_encode (pos _) fit (by omega)]
  simp only [boundary,seekColumn,show (j*4+t)/4 = j by omega,
    show (j*4+t)%4 = t by omega]
  exact h.seek hu ht _

theorem Matrix.result (m : Matrix d L u rev c q.2.2.1)
    (h : Short.Charted y z L d.1) (hu : u < Bins.owners (Bins.file z))
    (p : Positions d L u q.1) (hi : i < Short.extent L u) :
    raw (d,q,i) = Short.rawBit rev (Short.name L u i).2.1 c := by
  apply ThirtyTwo.result
  constructor
  intro j hj t ht
  simp only [rawTest,show (j*4+t)%4 = t by omega,p.rank _ hi t ht]
  exact decide_eq_decide.mpr (h.compare hu hi ht (m.seek j hj t ht))

end GMP.Near.Tiny
