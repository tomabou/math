import Rank2.Large.FrameInverse
import Rank2.Large.ShiftGap

/-! Restricting a displacement and its resolvent to a chosen set
of coordinate positions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer
variable {I J T K : Type} [Field K] [Fintype T] [DecidableEq T]
  {C X S : Matrix T T K} {W : Finset T}

def sectionM (C : Matrix T T K) (W : Finset T) :=
  axes K W * C * (axes K W)ᵀ

def embed (W : Finset T) (D : Matrix W W K) :=
  (axes K W)ᵀ * D * axes K W

def Supported (W : Finset T) (C : Matrix T T K) :=
  ∀ i j, (i ∉ W ∨ j ∉ W) → C i j = 0

theorem pick_eq (A : Matrix I T K) (W : Finset T) :
    A * (axes K W)ᵀ = pick A W := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,axes_mul]
  rfl

theorem section_eq (C : Matrix T T K) (W : Finset T) :
    sectionM C W = C.submatrix (↑) (↑) := by
  rw [sectionM,pick_eq,axes_mul]; rfl

theorem section_embed (W : Finset T) (D : Matrix W W K) :
    sectionM (embed W D) W = D := by
  rw [sectionM,embed,← Matrix.mul_assoc,← Matrix.mul_assoc,axes_transpose,Matrix.one_mul,
    Matrix.mul_assoc,axes_transpose,Matrix.mul_one]

theorem Supported.eq (h : Supported W X) : X = embed W (sectionM X W) := by
  have hr : ∀ U : Matrix T T K, (∀ i ∉ W, ∀ j, U i j = 0) →
      (axes K W)ᵀ * (axes K W * U) = U := by
    intro U hu
    have he := on_rows_restrict (1 : Matrix T T K) (W := U) (D := W) hu
    rw [Matrix.one_mul,← pick_eq,← axes_mul,Matrix.one_mul] at he
    exact he.symm
  have hl := congrArg Matrix.transpose (hr Xᵀ (fun i hi j => h j i (Or.inr hi)))
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose] at hl
  rw [embed,sectionM,← Matrix.mul_assoc,hr X (fun i hi j => h i j (Or.inl hi)),hl]

omit [DecidableEq T] in
theorem Supported.res (h : Supported W X) (hs : Resolves C X S) : Supported W S := by
  intro i j hi
  rcases hi with hi|hj
  · rw [← hs.left,Matrix.add_apply,h i j (Or.inl hi),zero_add,Matrix.mul_assoc,
      Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [h i k (Or.inl hi),zero_mul]
  · rw [← hs.right,Matrix.add_apply,h i j (Or.inr hj),zero_add,Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [h k j (Or.inr hj),mul_zero]

theorem embed_mul (W : Finset T) (C : Matrix T T K) (U V : Matrix W W K) :
    embed W U * C * embed W V = embed W (U * sectionM C W * V) := by
  simp only [embed,sectionM,Matrix.mul_assoc]

omit [Fintype T] in
theorem embed_add (W : Finset T) (U V : Matrix W W K) :
    embed W (U + V) = embed W U + embed W V := by
  rw [embed,Matrix.mul_add,Matrix.add_mul]; rfl

theorem embed_resolves {U V : Matrix W W K} (hs : Resolves (sectionM C W) U V) :
    Resolves C (embed W U) (embed W V) := by
  constructor
  · rw [embed_mul,← embed_add,hs.left]
  · rw [embed_mul,← embed_add,hs.right]

theorem section_resolves (h : Supported W X) (hs : Resolves C X S) :
    Resolves (sectionM C W) (sectionM X W) (sectionM S W) := by
  have hu := (h.res hs).eq
  have hx := h.eq
  constructor
  · have he := hs.left
    rw [hx,hu,embed_mul,← embed_add] at he
    exact by simpa only [section_embed] using congrArg (fun M => sectionM M W) he
  · have he := hs.right
    rw [hx,hu,embed_mul,← embed_add] at he
    exact by simpa only [section_embed] using congrArg (fun M => sectionM M W) he

theorem fold_transfer (L : Matrix I T K) (R : Matrix T J K) (W : Finset T)
    (D : Matrix W W K) :
    L * embed W D * R = pick L W * D * (R.submatrix ((↑) : W → T) id) := by
  rw [embed,← Matrix.mul_assoc,← Matrix.mul_assoc,pick_eq,
    Matrix.mul_assoc _ (axes K W),axes_mul]

end Rank2.Large
