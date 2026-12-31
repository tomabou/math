import NR53.Generated
import NR53.Problem

/-!
W.1. It suffices to limit the row count to the number of columns.
The subsequent doubled matrix has full row rank from its own unit
columns. We can thus retain zero rows and omit any packing of row IDs.
-/
set_option autoImplicit false
namespace NR53
open Matrix Finset Elim
variable {F : Type} [Field F] [DecidableEq F] {r n p : ℕ}

def flipTable (r n : ℕ) (X : Grid F) := rectangle n r (fun i j => X j i)

def short (r n : ℕ) (X : Grid F) :=
  let A := eliminate n r r (flipTable r n X)
  rectangle n n (fun i j => X (label r A i) j)

def compress (r n : ℕ) (X : Grid F) := if n < r then short r n X else X

theorem short_rel {J : Type} [Fintype J] (X : Grid F) (hr : 0 < r)
    {j : J → ℕ} (hj : ∀ k, j k < n) (c : J → F) :
    Relation n (short r n X) j c ↔ Relation r X j c := by
  let Y := flipTable r n X
  let A := eliminate n r r Y
  have h := eliminate_spec (le_refl r) n Y
  have e (l : ℕ) (hl : l < r) (k : J) :
      X l (j k) = ∑ i : Fin n, X (label r A i.val) (j k) * A.2 i.val l := by
    have a := Same.expand h.1 h.2 le_rfl hl (j k) (hj k)
    change Y (j k) l = ∑ i : Fin n, Y (j k) (label r A i.val) * A.2 i.val l at a
    simpa only [Y,flipTable,rectangle_in _ (hj k) hl,
      rectangle_in _ (hj k) (label_lt hr A _)] using a
  have u (i : ℕ) (hi : i < n) :
      ∑ k, short r n X i (j k) * c k = ∑ k, X (label r A i) (j k) * c k := by
    simp only [short,rectangle_in _ hi (hj _)]
    rfl
  constructor
  · intro g l hl
    simp_rw [e l hl,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_eq_zero
    intro i _
    have v := (u i.val i.isLt).symm.trans (g _ i.isLt)
    convert congrArg (fun y => y * A.2 i.val l) v using 1
    · simp only [Finset.sum_mul]
      exact sum_congr rfl fun k _ => mul_right_comm _ _ _
    · simp
  · exact fun g i hi => (u i hi).trans (g _ (label_lt hr A i))

theorem compress_rel {J : Type} [Fintype J] (r : ℕ) (X : Grid F)
    {j : J → ℕ} (hj : ∀ k, j k < n) (c : J → F) :
    Relation (min r n) (compress r n X) j c ↔ Relation r X j c := by
  by_cases h : n < r
  · rw [min_eq_right h.le,compress,ite_eq_left h]
    exact short_rel X (by omega) hj c
  · simp [compress,h,min_eq_left (Nat.le_of_not_lt h)]

def cols (J : Selection p) (j : ↥J × Bool) := 2*j.1.val.val+leg j.2

theorem cols_lt (J : Selection p) (j : ↥J × Bool) : cols J j < 2*p := by
  have := j.1.val.isLt
  unfold cols leg
  split <;> omega

def asMat (r p : ℕ) (X : Grid F) : Mat F r p :=
  Matrix.of fun i j => X i.val (2*j.1.val+leg j.2)

omit [DecidableEq F] in
theorem free_rel (r : ℕ) (X : Grid F) (J : Selection p) :
    Free (asMat r p X) J ↔
      ∀ c, Relation r X (cols J) c → ∀ j, c j = 0 := by
  rw [free_iff,Fintype.linearIndependent_iff]
  apply forall_congr'
  intro c
  have e : (∑ i, c i • (selected (asMat r p X) J).col i) = 0 ↔
      Relation r X (cols J) c := by
    simp only [funext_iff,Finset.sum_apply,Pi.smul_apply,Matrix.col_apply,selected,
      Matrix.submatrix_apply,id_eq,asMat,of_apply,smul_eq_mul,Pi.zero_apply]
    constructor
    · intro h i hi
      simpa only [cols,mul_comm] using h ⟨i,hi⟩
    · intro h i
      simpa only [cols,mul_comm] using h i.val i.isLt
  rw [e]

theorem compress_free (r : ℕ) (X : Grid F) (J : Selection p) :
    Free (asMat (min r (2*p)) p (compress r (2*p) X)) J ↔
      Free (asMat r p X) J := by
  rw [free_rel,free_rel]
  exact forall_congr' fun c => by rw [compress_rel r X (cols_lt J) c]

end NR53
