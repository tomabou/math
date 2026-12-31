import Rank2.InverseHeight

/-!
# A normalized row space

Each row of M is in the span of the rows of Y iff M is obtained by
left multiplication. We maintain distinct pivot columns e with
Y[:,e] = 1. The source matrix can be taken from the input rows and
bounds all heights without iterating an inverse-height estimate.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix

variable {I J U V T K : Type} [Field K]

def Reduced [DecidableEq I] (e : I → J) (Y : Matrix I J K) :=
  Y.submatrix id e = 1

def Spans [Fintype I] (Y : Matrix I J K) (M : Matrix U J K) :=
  ∃ D : Matrix U I K, D*Y = M

def Source [Fintype I] (g : Gauge K) (b : ℕ) (Y : Matrix I J K) :=
  ∃ A : Matrix I J K, Small g b A ∧ Spans A Y

variable [Fintype I] {e : I → J} {Y : Matrix I J K}
    {M N : Matrix U J K} {A : Matrix V J K}

theorem cols_mul (D : Matrix U I K) (Y : Matrix I J K) (q : T → J) :
    (D*Y).submatrix id q = D * Y.submatrix id q := by
  rw [submatrix_mul _ _ id id q Function.bijective_id,submatrix_id_id]

theorem rows_mul (D : Matrix U I K) (Y : Matrix I J K) (f : T → U) :
    (D*Y).submatrix f id = D.submatrix f id * Y := by
  rw [submatrix_mul _ _ _ id id Function.bijective_id,submatrix_id_id]

theorem cols_sub (M N : Matrix U J K) (q : T → J) :
    (M-N).submatrix id q = M.submatrix id q - N.submatrix id q := rfl

theorem rows_sub (M N : Matrix U J K) (q : T → U) :
    (M-N).submatrix q id = M.submatrix q id - N.submatrix q id := rfl

theorem Spans.zero (Y : Matrix I J K) : Spans Y (0 : Matrix U J K) :=
  ⟨0, Matrix.zero_mul _⟩

theorem Spans.refl (Y : Matrix I J K) : Spans Y Y := by
  classical
  exact ⟨1,Matrix.one_mul _⟩

theorem Spans.add (h : Spans Y M) (h' : Spans Y N) : Spans Y (M+N) := by
  obtain ⟨D,rfl⟩ := h
  obtain ⟨E,rfl⟩ := h'
  exact ⟨D+E,Matrix.add_mul ..⟩

theorem Spans.sub (h : Spans Y M) (h' : Spans Y N) : Spans Y (M-N) := by
  obtain ⟨D,rfl⟩ := h
  obtain ⟨E,rfl⟩ := h'
  exact ⟨D-E,Matrix.sub_mul ..⟩

theorem Spans.left [Fintype U] (h : Spans Y M) (L : Matrix V U K) : Spans Y (L*M) := by
  obtain ⟨D,rfl⟩ := h
  exact ⟨L*D,Matrix.mul_assoc ..⟩

theorem Spans.trans [Fintype U] (h : Spans Y M) (h' : Spans M A) : Spans Y A := by
  obtain ⟨L,rfl⟩ := h'
  exact h.left L

theorem Spans.rows (h : Spans Y M) (f : V → U) : Spans Y (M.submatrix f id) := by
  obtain ⟨D,rfl⟩ := h
  exact ⟨_,(rows_mul ..).symm⟩

theorem Spans.stack (h : Spans Y M) (h' : Spans Y A) :
    Spans Y (fromRows M A) := by
  obtain ⟨D,rfl⟩ := h
  obtain ⟨E,rfl⟩ := h'
  exact ⟨fromRows D E,fromRows_mul ..⟩

theorem Spans.top [Fintype U] (Y : Matrix I J K) (M : Matrix U J K) :
    Spans (fromRows Y M) Y :=
  (Spans.refl (fromRows Y M)).rows Sum.inl

theorem Spans.bottom [Fintype U] (Y : Matrix I J K) (M : Matrix U J K) :
    Spans (fromRows Y M) M :=
  (Spans.refl (fromRows Y M)).rows Sum.inr

theorem Spans.extend [Fintype V] (h : Spans Y M) (A : Matrix V J K) :
    Spans (fromRows Y A) M := (Spans.top Y A).trans h

variable [DecidableEq I]

omit [Fintype I] in
theorem Reduced.injective (h : Reduced e Y) : Function.Injective e := by
  intro i j he
  by_contra hn
  have hi : Y i (e i) = 1 := (congrArg (fun M => M i i) h).trans (one_apply_eq i)
  have hj : Y i (e j) = 0 := (congrArg (fun M => M i j) h).trans (one_apply_ne hn)
  rw [he,hj] at hi
  exact zero_ne_one hi

theorem Reduced.expand (h : Reduced e Y) (hm : Spans Y M) :
    M.submatrix id e * Y = M := by
  obtain ⟨D,rfl⟩ := hm
  rw [cols_mul,h,Matrix.mul_one]

theorem Reduced.zero (h : Reduced e Y) (hm : Spans Y M) :
    M.submatrix id e = 0 ↔ M = 0 := by
  constructor
  · intro hz
    rw [← h.expand hm,hz,Matrix.zero_mul]
  · intro hz
    rw [hz]
    rfl

theorem Reduced.eq (h : Reduced e Y) (hm : Spans Y M) (hn : Spans Y N) :
    M.submatrix id e = N.submatrix id e ↔ M = N := by
  rw [← sub_eq_zero,← cols_sub,h.zero (hm.sub hn),sub_eq_zero]

theorem Reduced.member (h : Reduced e Y) :
    Spans Y M ↔ M.submatrix id e * Y = M :=
  ⟨fun hm => h.expand hm,fun he => ⟨_,he⟩⟩

theorem Reduced.reconstruct (h : Reduced e Y) {A : Matrix I J K} (ha : Spans A Y) :
    (A.submatrix id e).det ≠ 0 ∧ Y = (A.submatrix id e)⁻¹ * A := by
  obtain ⟨D,rfl⟩ := ha
  rw [Reduced,cols_mul] at h
  exact ⟨Matrix.det_ne_zero_of_left_inverse h,by rw [inv_eq_left_inv h]⟩

theorem Source.small {N b : ℕ} {g : Gauge K} [Fintype J]
    (h : Source g b Y) (hr : Reduced e Y)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    Small g (multH N (invH N b) b) Y := by
  obtain ⟨A,ha,hs⟩ := h
  obtain ⟨hd,he⟩ := hr.reconstruct hs
  rw [he]
  exact ((ha.submatrix id e).inverse hi hd).mul ha hi hi hj

end Rank2.Forest.Space

