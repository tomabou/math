import Rank2.Forest.Supplement

/-!
# An augmented column basis

The maintained labels select real columns of M and unit columns to
complete a square invertible submatrix. The transformation is always
the inverse of that particular submatrix of the current M. This fact is
important for heights as well as for testing auxiliary pivots.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame
open Matrix

variable {I J U K : Type} [Field K]

abbrev Labels (I J : Type) := I → J ⊕ I
abbrev RealSlot (L : Labels I J) := {i // (L i).isLeft = true}

def pos (L : Labels I J) (i : RealSlot L) : J := (L i).getLeft i.property

def count [Fintype I] (L : Labels I J) := Fintype.card (RealSlot L)

def basis [DecidableEq I] (M : Matrix I J K) (L : Labels I J) :=
  (fromCols M (1 : Matrix I I K)).submatrix id L

structure Data (I J K : Type) where
  labels : Labels I J
  left : Matrix I I K
  rows : Matrix I J K

variable [Fintype I] [DecidableEq I] {M : Matrix I J K} {L : Labels I J}
    {F : Data I J K}

structure Valid (M : Matrix I J K) (F : Data I J K) : Prop where
  transform : F.left * basis M F.labels = 1
  coordinates : F.left * M = F.rows

def Full (F : Data I J K) := ∀ i, (F.labels i).isLeft = false → ∀ j, F.rows i j = 0

omit [Fintype I] [DecidableEq I] [Field K] in
theorem label_pos (L : Labels I J) (i : RealSlot L) :
    L i = .inl (pos L i) := by
  have he (z : J ⊕ I) (h : z.isLeft = true) : z = .inl (z.getLeft h) := by
    cases z
    · rfl
    · contradiction
  exact he _ i.property
omit [Fintype I] in
theorem selected (M : Matrix I J K) (L : Labels I J) :
    (basis M L).submatrix id (Subtype.val : RealSlot L → I) = M.submatrix id (pos L) := by
  ext i j
  change fromCols M (1 : Matrix I I K) i (L j) = M i (pos L j)
  rw [label_pos L j]
  rfl

theorem Valid.inverse (h : Valid M F) :
    (basis M F.labels)⁻¹ = F.left :=
  inv_eq_left_inv h.transform

theorem Valid.right (h : Valid M F) : basis M F.labels * F.left = 1 := by
  rw [← h.inverse, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (det_ne_zero_of_left_inverse h.transform))]

theorem Valid.expand (h : Valid M F) : basis M F.labels * F.rows = M := by
  rw [← h.coordinates,← Matrix.mul_assoc,h.right,Matrix.one_mul]

theorem Valid.real_inverse (h : Valid M F) :
    F.rows.submatrix (Subtype.val : RealSlot F.labels → I) (pos F.labels) = 1 := by
  ext i j
  have e := congrArg (fun A => A i.val j.val) h.transform
  rw [← h.coordinates]
  change (F.left*M) i.val (pos F.labels j) = _
  simpa [Matrix.mul_apply,basis,label_pos F.labels j,Matrix.one_apply,Subtype.val_inj] using e

theorem Valid.lower [Fintype J] (h : Valid M F) : count F.labels ≤ M.rank := by
  have he := Matrix.rank_submatrix_le F.rows (Subtype.val : RealSlot F.labels → I) (pos F.labels)
  rw [h.real_inverse,Matrix.rank_one,← h.coordinates] at he
  exact he.trans (Matrix.rank_mul_le_right ..)
theorem Full.coordinates (h : Valid M F) (hf : Full F) :
    M.submatrix id (pos F.labels) *
      F.rows.submatrix (Subtype.val : RealSlot F.labels → I) id = M := by
  let f : RealSlot F.labels ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  rw [← selected]
  change (basis M F.labels).submatrix id f * F.rows.submatrix f id = M
  rw [Space.contract f,h.expand]
  intro i hi u j
  have hz : (F.labels i).isLeft = false := by
    cases he : (F.labels i).isLeft
    · rfl
    · exact (hi ⟨⟨i,he⟩,rfl⟩).elim
  rw [hf _ hz,mul_zero]

theorem Full.hits (h : Valid M F) (hf : Full F) :
    Space.Hits M (pos F.labels) := ⟨_,hf.coordinates h⟩

theorem Full.upper [Fintype J] (h : Valid M F) (hf : Full F)
    (w : Matrix I Unit K) (v : Matrix Unit J K) :
    (M+w*v).rank ≤ count F.labels + 1 := by
  let A := fromCols (M.submatrix id (pos F.labels)) w
  let B := fromRows (F.rows.submatrix (Subtype.val : RealSlot F.labels → I) id) v
  have e : A*B = M+w*v := by
    exact (fromCols_mul_fromRows ..).trans (congrArg (· + w*v) (hf.coordinates h))
  rw [← e]
  have hi := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  simpa [count] using hi
omit [DecidableEq I] [Field K] in
theorem count_le (L : Labels I J) : count L ≤ Fintype.card I :=
  Fintype.card_le_of_injective _ Subtype.val_injective

omit [Field K] in
theorem count_update (L : Labels I J) (i : I) (j : J ⊕ I) :
    count (Function.update L i j) + (if (L i).isLeft then 1 else 0) =
      count L + (if j.isLeft then 1 else 0) := by
  simp only [count,RealSlot,Fintype.card_subtype,Finset.card_filter]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add (Finset.univ : Finset I)
      (fun k => if (L k).isLeft then 1 else 0) (Finset.mem_univ i)]
  have hx : ∑ k ∈ Finset.univ.erase i,
        (if (Function.update L i j k).isLeft then 1 else 0) =
      ∑ k ∈ Finset.univ.erase i, if (L k).isLeft then 1 else 0 := by
    exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hx,Function.update_self]
  omega

end Rank2.Forest.Frame
