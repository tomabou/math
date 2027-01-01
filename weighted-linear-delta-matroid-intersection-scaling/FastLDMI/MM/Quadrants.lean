import FastLDMI.MM.Schur
import Mathlib.Algebra.BigOperators.Fin

/-! Two contiguous halves and their Schur updates. -/

namespace FastLDMI.MM.Schur
open Matrix Finset

variable {F : Type} [Field F] {n : ℕ}

/-- The first half has tag `false` and the second half has tag `true`. -/
def atHalf (p : Bool) (i : Fin n) : Fin (n+n) :=
  if p then Fin.natAdd n i else Fin.castAdd n i

theorem halves (i : Fin (n+n)) : ∃ p j, i = atHalf p j := by
  refine Fin.addCases (m := n) (n := n) ?_ ?_ i
  · intro j
    exact ⟨false,j,rfl⟩
  · intro j
    exact ⟨true,j,rfl⟩

@[simp] theorem half_eq {p q : Bool} {i j : Fin n} :
    atHalf p i = atHalf q j ↔ p = q ∧ i = j := by
  cases p <;> cases q <;> simp [atHalf, Fin.ext_iff] <;> omega

@[simp] theorem half_lt {p : Bool} {i j : Fin n} :
    atHalf p i < atHalf p j ↔ i < j := by
  cases p
  · rfl
  · change n + i.val < n + j.val ↔ i.val < j.val
    omega

theorem before (i j : Fin n) : atHalf false i < atHalf true j := by
  change i.val < n + j.val
  omega

def cut (p q : Bool) (A : Sq F (n+n)) : Sq F n :=
  A.submatrix (atHalf p) (atHalf q)

def inHalf (p : Bool) (x : Fin n → F) (i : Fin (n+n)) : F :=
  Fin.addCases (m := n) (n := n) (motive := fun _ => F)
    (fun j => if p then 0 else x j) (fun j => if p then x j else 0) i

def insertBlock (p q : Bool) (H : Sq F n) : Sq F (n+n) :=
  Matrix.of fun i j => inHalf p (fun u => inHalf q (H u) j) i

@[simp] theorem inHalf_atHalf (p u : Bool) (x : Fin n → F) (i : Fin n) :
    inHalf p x (atHalf u i) = if p = u then x i else 0 := by
  cases p <;> cases u <;> simp only [atHalf, inHalf, Bool.false_eq_true, Bool.true_eq_false,
    if_false, if_true, Fin.addCases_left, Fin.addCases_right]

@[simp] theorem block_at (p q u v : Bool) (H : Sq F n) (i j : Fin n) :
    insertBlock p q H (atHalf u i) (atHalf v j) =
      if p = u ∧ q = v then H i j else 0 := by
  simp only [insertBlock, Matrix.of_apply, inHalf_atHalf, ite_and]

omit [Field F] in
theorem cut_transpose (p q : Bool) (A : Sq F (n+n)) :
    cut p q Aᵀ = (cut q p A)ᵀ := rfl

theorem block_transpose (p q : Bool) (H : Sq F n) :
    (insertBlock p q H)ᵀ = insertBlock q p Hᵀ := by
  ext i j
  obtain ⟨u,k,rfl⟩ := halves i
  obtain ⟨v,l,rfl⟩ := halves j
  simp [and_comm]

theorem cut_mul (u v : Bool) (A B : Sq F (n+n)) :
    cut u v (A * B) = cut u false A * cut false v B + cut u true A * cut true v B := by
  ext i j
  simp only [cut, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]
  rfl

theorem cut_block (p q u v : Bool) (H : Sq F n) :
    cut u v (insertBlock p q H) = if p = u ∧ q = v then H else 0 := by
  ext i j
  simp only [cut, Matrix.submatrix_apply, block_at]
  split <;> rfl

theorem cut_mul_block (p q u v : Bool) (A : Sq F (n+n)) (H : Sq F n) :
    cut u v (A * insertBlock p q H) = if q = v then cut u p A * H else 0 := by
  rw [cut_mul,cut_block,cut_block]
  cases p <;> by_cases h : q = v <;> simp [h]

theorem mul_block_at (p q u v : Bool) (A : Sq F (n+n)) (H : Sq F n) (i j : Fin n) :
    (A * insertBlock p q H) (atHalf u i) (atHalf v j) =
      if q = v then (cut u p A * H) i j else 0 := by
  change cut u v (A * insertBlock p q H) i j = _
  rw [cut_mul_block]
  split <;> rfl

theorem cut_sandwich (p q u v : Bool) (A B : Sq F (n+n)) (H : Sq F n) :
    cut u v (A * insertBlock q p H * B) = cut u q A * H * cut p v B := by
  rw [cut_mul, cut_mul_block, cut_mul_block]
  cases p <;> simp

theorem cut_sub (p q : Bool) (A B : Sq F (n+n)) :
    cut p q (A - B) = cut p q A - cut p q B := rfl

@[simp] theorem cut_zero (p q : Bool) : cut p q (0 : Sq F (n+n)) = 0 := rfl

/-- The row invariant lifts if the previous row block of the selected
column block has already vanished. -/
theorem Front.block {p q : Bool} {A : Sq F (n+n)} {H : Sq F n}
    (f : Front (cut p q A) H) (prior : p = true → cut false q A = 0) :
    Front A (insertBlock q p H) := by
  constructor
  · intro i j hij
    obtain ⟨u,i,rfl⟩ := halves i
    obtain ⟨v,j,rfl⟩ := halves j
    rw [mul_block_at]
    split
    · rename_i e
      subst v
      by_cases h : u = p
      · subst u; exact f.tri _ _ (half_lt.mp hij)
      · cases u <;> cases p
        · exact (h rfl).elim
        · rw [prior rfl, Matrix.zero_mul]; rfl
        · exact ((before j i).not_gt hij).elim
        · exact (h rfl).elim
    · rfl
  · intro i
    obtain ⟨u,i,rfl⟩ := halves i
    by_cases h : p = u
    · subst u
      rcases f.choose i with hz|hu
      · left
        intro j
        obtain ⟨v,j,rfl⟩ := halves j
        simp [hz]
      · right
        intro j
        obtain ⟨v,j,rfl⟩ := halves j
        by_cases e : p = v
        · subst v
          simp [mul_block_at,hu,Matrix.one_apply]
        · simp [mul_block_at,e]
    · left
      intro j
      obtain ⟨v,j,rfl⟩ := halves j
      simp [h]

theorem Partial.block {p q : Bool} {A : Sq F (n+n)} {H : Sq F n}
    (f : Partial (cut p q A) H)
    (priorRow : p = true → cut false q A = 0)
    (priorCol : q = true → cut p false A = 0) :
    Partial A (insertBlock q p H) where
  rows := f.rows.block priorRow
  cols := by
    rw [block_transpose]
    apply Front.block (p := q) (q := p)
    · rw [cut_transpose]; exact f.cols
    · intro h
      rw [cut_transpose, priorCol h, transpose_zero]

/-- One correction, including all quadrants outside of the pivot. -/
theorem cut_residual (p q u v : Bool) (A G : Sq F (n+n)) (H : Sq F n) :
    cut u v (residual A (update A G (insertBlock q p H))) =
      cut u v (residual A G) - cut u q (residual A G) * H * cut p v (residual A G) := by
  rw [residual_update, cut_sub, cut_sandwich]

end FastLDMI.MM.Schur
