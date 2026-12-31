import Rank2.Large.CompressRows

/-! The same bounded row span controls all past inner shifts. It also
suffices for the off-group part of each currently requested block. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Module Finset Transfer

variable {I J T U K : Type} [Field K]
  [Fintype I] [Fintype J] [Fintype T] [Fintype U]

def Rows (A : Matrix I T K) (V : Submodule K (T → K)) :=
  Aᵀ.mulVecLin.range ≤ V

namespace Rows
variable {A B : Matrix I T K} {V V' : Submodule K (T → K)}

omit [Fintype T] in
theorem self (A : Matrix I T K) : Rows A Aᵀ.mulVecLin.range := le_rfl

omit [Fintype T] in
theorem mono (h : Rows A V) (he : V ≤ V') : Rows A V' := h.trans he

omit [Fintype T] in
theorem entry (h : Rows A V) (i : I) : A.row i ∈ V := h (cols_range i)

omit [Fintype T] in
theorem of_entry (h : ∀ i, A.row i ∈ V) : Rows A V := range_le h

omit [Fintype T] in
theorem mul (h : Rows A V) (D : Matrix J I K) : Rows (D*A) V := by
  unfold Rows
  rw [Matrix.transpose_mul]
  exact (mul_range _ _).trans h

omit [Fintype T] in
theorem add (h : Rows A V) (h' : Rows B V) : Rows (A+B) V :=
  of_entry fun i => Submodule.add_mem _ (h.entry i) (h'.entry i)

omit [Fintype T] in
theorem sub (h : Rows A V) (h' : Rows B V) : Rows (A-B) V :=
  of_entry fun i => Submodule.sub_mem _ (h.entry i) (h'.entry i)

omit [Fintype T] in
theorem factor {B : Matrix J T K} (h : Rows A Bᵀ.mulVecLin.range) :
    ∃ D : Matrix I J K, A = D*B := by
  choose f hf using fun i => h.entry i
  refine ⟨Matrix.of f,?_⟩
  ext i j
  exact (congrFun (hf i) j).symm.trans (by simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,mul_comm])

variable [DecidableEq I] [DecidableEq T] [DecidableEq J]
  {D D' : Finset I} {Y : Finset I} {Z : Finset J} {W F : Finset T}

omit [Fintype T] [DecidableEq T] in
theorem restrict (h : Rows (axes K D*A) V) (hs : D' ⊆ D) :
    Rows (axes K D'*A) V := by
  rw [axes_mul] at h ⊢
  exact of_entry fun i => h.entry ⟨i.1,hs i.2⟩

omit [Fintype T] [DecidableEq T] in
theorem space_iff : Rows (axes K D*A) V ↔ space Aᵀ D ≤ V := by
  rw [Rows,axes_mul,space_range]
  rfl

omit [Fintype T] [DecidableEq T] in
theorem from_space (h : space Aᵀ D ≤ V) : Rows (axes K D*A) V := space_iff.mpr h

omit [DecidableEq I] in
theorem unit_iff : Rows (axes K W) V ↔ space (1 : Matrix T T K) W ≤ V := by
  rw [← Matrix.one_mul (1 : Matrix T T K), Matrix.one_mul, ← Matrix.transpose_one,
    ← space_iff,Matrix.mul_one]

variable {S C : Matrix T T K} {L : Matrix I T K} {R : Matrix T J K}

theorem inner_diff (hw : Supported W S) (hc : Rows (axes K W*C) V)
    (hl : Rows (axes K Y*L) V) (R : Matrix T J K) (Z : Finset J)
    (q : Matrix Z Y K) :
    Rows (inner C S L R (raise Y Z q) - C) V := by
  have hs : Rows (S*C) V := by
    rw [hw.eq,embed,Matrix.mul_assoc _ (axes K W)]
    exact hc.mul _
  have ht : Rows (axes K Y * moveL C S L) V := by
    rw [moveL,Matrix.mul_add,Matrix.mul_assoc L,← Matrix.mul_assoc (axes K Y)]
    exact hl.add (hs.mul _)
  have hu := ht.mul (moveR C S R * (axes K Z)ᵀ*q)
  rw [inner,advance,sub_right_comm,add_sub_cancel_left,Matrix.mul_assoc]
  apply (hs.mul C).sub
  simpa only [raise,Matrix.mul_assoc] using hu

theorem inner_off (hw : Supported W S)
    (hc : Rows (axes K W*C) V) (hl : Rows (axes K Y*L) V)
    (hb : Rows (axes K F*C) V) (hu : Rows (axes K F) V)
    (R : Matrix T J K) (Z : Finset J) (q : Matrix Z Y K) :
    let A := inner C S L R (raise Y Z q)
    Rows (axes K F * A - sectionM A F * axes K F) V := by
  intro A
  have h := (inner_diff hw hc hl R Z q).mul (axes K F)
  rw [Matrix.mul_sub] at h
  exact (show Rows (axes K F*A) V from by
    have hh := h.add hb
    rwa [sub_add_cancel] at hh).sub (hu.mul _)

end Rows
end Rank2.Large
