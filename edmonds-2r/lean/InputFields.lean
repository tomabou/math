import Peak
import HeightQ
import HeightAux

/-! # Integer grids and auxiliary powers

For rational inputs the grid starts at zero. A bound on the input bit
length enters only the height theorem. For general fields we use powers
of the auxiliary indeterminate and represent an output coordinate by
one of the three labels for 1, t and t².
-/

set_option autoImplicit false
noncomputable section
namespace SymbolicRank.Edmonds
variable {m n p : ℕ}

/-- Maximum ordinary binary length of an input fraction, zero for an
empty input array. -/
def Input.bits (u : Input m n p ℚ) :=
  Finset.univ.sup (fun i => ratBinarySize (u.data i))

def Input.limit (u : Input m n p ℚ) :=
  (u.bits + 1) * degreeBound (size m n p)

theorem Input.bounded (u : Input m n p ℚ) (i : Cells m n p) :
    ht (u.data i) ≤ u.bits :=
  (rat_binary_size _).1.trans (Finset.le_sup (f := fun j => ratBinarySize (u.data j))
    (Finset.mem_univ i))

def integers (k : ℕ) (j : Fin k) : ℚ := (j.val : ℚ)

theorem integer_injective (k : ℕ) : Function.Injective (integers k) :=
  fun _ _ h => Fin.ext (Nat.cast_injective (R := ℚ) h)

def rationalPoint (j : Fin 3) : ℚ := (j.val : ℚ)

def powers (F : Type) [Field F] (k : ℕ) (i : Fin k) := auxGen F ^ i.val

theorem powers_injective (F : Type) [Field F] (k : ℕ) :
    Function.Injective (powers F k) :=
  fun _ _ h => Fin.ext (auxGen_pow_injective F h)

variable {F : Type} [Field F]

/-- This property uses the rank of the pencil over the original field.
Only the witnessing substitution uses the rational function field. -/
def Input.validOverAux (u : Input m n p F) (c : Answer m n p) :=
  let d := u.map (constants F)
  let w := value d.A d.B (powers F 3 ∘ c.labels)
  commRank (pencilMatrix u.A u.B) = c.rank ∧ w.rank = c.rank ∧
    (w.submatrix c.rows c.cols).det ≠ 0

end SymbolicRank.Edmonds
