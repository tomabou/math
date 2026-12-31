import PITLine
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Inputs of different orders

An input has one Boolean address flag per possible row of each term.
The active rows and columns define the square matrix for that term.
Unused scalar cells are arbitrary. A program will supply the missing
identity block explicitly. Full flags are the usual common-order case.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm

abbrev Flags (m : ℕ) := Fin m → Bool
abbrev Problem (s m n : ℕ) (F : Type) := (Fin s → Flags m) × Batch s m n F

variable {s d m n : ℕ} {F : Type} [Field F] {R : Type}

abbrev Active (u : Flags m) := {i : Fin m // u i = true}
abbrev Inactive (u : Flags m) := {i : Fin m // ¬ u i = true}

def panel (u : Flags m) (A : Mat m m R) : Matrix (Active u) (Active u) R :=
  A.submatrix Subtype.val Subtype.val

def ValidInput (d : ℕ) (q : Problem s m n F) : Prop :=
  ∀ j i, (panel (q.1 j) ((q.2 j).2.2 i)).rank ≤ d

def polynomial (q : Problem s m n F) : PencilRing (Fin n) F :=
  ∑ j, MvPolynomial.C (q.2 j).1 *
    (pencilMatrix (panel (q.1 j) (q.2 j).2.1)
      (fun i => panel (q.1 j) ((q.2 j).2.2 i))).det

def fill [Zero R] [One R] (u : Flags m) (b : Bool) (A : Mat m m R) : Mat m m R :=
  Matrix.of fun i j =>
    if u i then (if u j then A i j else 0)
    else if b then (if i = j then 1 else 0) else 0

def pad (q : Problem s m n F) : Batch s m n F :=
  fun j => ((q.2 j).1, fill (q.1 j) true (q.2 j).2.1,
    fun i => fill (q.1 j) false ((q.2 j).2.2 i))

private def order (u : Flags m) : Active u ⊕ Inactive u ≃ Fin m :=
  Equiv.sumCompl (fun i => u i = true)

private lemma blocks [CommRing R] (u : Flags m) (b : Bool) (A : Mat m m R) :
    (fill u b A).submatrix (order u) (order u) =
      Matrix.fromBlocks (panel u A) 0 0 (if b then 1 else 0) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [fill,order,panel,i.property,j.property]
  · simp [fill,order,i.property,j.property]
  · have ne : i.val ≠ j.val := fun e => i.property (e.symm ▸ j.property)
    simp [fill,order,i.property,ne]
  · cases b <;> simp [fill,order,i.property,Matrix.one_apply,Subtype.ext_iff]

lemma rank_fill (u : Flags m) (A : Mat m m F) : (fill u false A).rank ≤ (panel u A).rank := by
  let L : Matrix (Active u ⊕ Inactive u) (Active u) F := Matrix.fromRows 1 0
  let D : Matrix (Active u) (Active u ⊕ Inactive u) F := Matrix.fromCols 1 0
  have h : (fill u false A).submatrix (order u) (order u) = L * panel u A * D := by
    rw [blocks]
    unfold L D
    rw [Matrix.fromRows_mul,Matrix.fromRows_mul_fromCols]
    simp
  rw [← Matrix.rank_submatrix _ (order u) (order u),h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma det_fill [CommRing R] (u : Flags m) (A : Mat m m R) :
    (fill u true A).det = (panel u A).det := by
  rw [← Matrix.det_submatrix_equiv_self (order u),blocks]
  simp

lemma pad_valid {q : Problem s m n F} (h : ValidInput d q) : Admissible d (pad q) :=
  fun j i => (rank_fill (q.1 j) ((q.2 j).2.2 i)).trans (h j i)

lemma formal_pad (q : Problem s m n F) : formal (pad q) = polynomial q := by
  apply Finset.sum_congr rfl
  intro j _
  let u := q.1 j
  let p := (q.2 j).2
  have a : pencilMatrix (fill u true p.1) (fun i => fill u false (p.2 i)) =
      fill u true (pencilMatrix p.1 p.2) := by
    ext k l
    cases e : u k <;> cases h : u l <;> by_cases eq : k = l <;>
      simp [pencilMatrix,fill,Matrix.sum_apply,Matrix.map_apply,e,h,eq]
  have b : panel u (pencilMatrix p.1 p.2) =
      pencilMatrix (panel u p.1) (fun i => panel u (p.2 i)) := by
    ext k l
    simp [panel,pencilMatrix,Matrix.sum_apply,Matrix.map_apply]
  change MvPolynomial.C (q.2 j).1 *
    (pencilMatrix (fill u true p.1) (fun i => fill u false (p.2 i))).det = _
  rw [a,det_fill,b]

/-- In the common-order encoding all addresses are active. -/
def full (p : Batch s m n F) : Problem s m n F := (fun _ _ => true,p)

theorem pad_full (p : Batch s m n F) : pad (full p) = p := by
  funext j
  apply Prod.ext rfl
  apply Prod.ext
  · ext i k
    simp [pad,full,fill]
  · funext a
    ext i k
    simp [pad,full,fill]

theorem polynomial_full (p : Batch s m n F) : polynomial (full p) = formal p := by
  rw [← formal_pad,pad_full]

theorem valid_full {p : Batch s m n F} (h : Admissible d p) : ValidInput d (full p) :=
  fun j i => (subRank ((p j).2.2 i) _ _).trans (h j i)

end BoundedRank.PIT
