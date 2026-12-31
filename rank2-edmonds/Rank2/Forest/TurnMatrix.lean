import Rank2.Forest.TurnErase

/-! A complete low-rank expansion of the changed complementary table.
Both past and new bases are in normalized form, and the new pivot
columns of the old basis give the coefficients of the correction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Turn
open Matrix Frame.Padding
open scoped Classical

variable {I J T K : Type} [Field K] (a : Turn I J T)
    {Y : Matrix I J K} {Z : Matrix (I ⊕ T) J K}

def part (Y : Matrix I J K) :=
  -extendTo a.exchange (Y.submatrix (Subtype.val : a.Past → I) a.q)

def right (Z : Matrix (I ⊕ T) J K) :=
  cut a.now (Z.submatrix Sum.inr id)

def left [DecidableEq I] [DecidableEq T] (Y : Matrix I J K) : Matrix a.Next a.Steps K :=
  fromCols (a.drop Y) (fromCols (a.part Y) (a.place (K := K)))

def rows [DecidableEq J] (Z : Matrix (I ⊕ T) J K) : Matrix a.Steps J K :=
  fromRows (a.erase (K := K)) (fromRows (a.right Z) (a.insert Z))

variable [Fintype T]

def Modified (Y : Matrix I J K) (Z : Matrix (I ⊕ T) J K) :=
  Z.submatrix Sum.inl id = Y - Y.submatrix id a.q * Z.submatrix Sum.inr id

omit [Fintype T] in
theorem part_old (Y : Matrix I J K) (i : a.Past) (k : T) :
    a.part Y (a.keep i) k = -Y i.val (a.q k) := by
  change a.part Y (a.exchange (.inl i)) k = _
  simp only [part,Matrix.neg_apply,extendTo,submatrix_apply,Equiv.symm_apply_apply]
  rfl

omit [Fintype T] in
theorem part_new (Y : Matrix I J K) (d : a.Fresh) (k : T) :
    a.part Y d.val k = 0 := by
  change a.part Y (a.exchange (.inr d)) k = _
  simp only [part,Matrix.neg_apply,extendTo,submatrix_apply,Equiv.symm_apply_apply]
  exact neg_zero

theorem modified_old (h : a.Modified Y Z)
    (i : a.Past) (j : J) :
    cut a.now (a.seed Y) (a.keep i) j +
      (a.part Y*a.right Z) (a.keep i) j = a.target Z (a.keep i) j := by
  have he := congrArg (fun M => M i.val j) h
  change Z (.inl i.val) j = Y i.val j -
    (Y.submatrix id a.q * Z.submatrix Sum.inr id) i.val j at he
  unfold right
  rw [← cut_mul,cut_apply,cut_apply]
  change _ = if a.now j then 0 else Z (.inl i.val) j
  split
  · exact add_zero _
  next hj =>
  have h₀ : a.old j = false := Bool.eq_false_iff.mpr fun hn => hj (a.keeps _ hn)
  rw [seed_old,ite_eq_right (Bool.eq_false_iff.mp h₀),he]
  simp only [Matrix.mul_apply,part_old,Matrix.submatrix_apply,id_eq,neg_mul,
    Finset.sum_neg_distrib,sub_eq_add_neg]

theorem modified_new (Y : Matrix I J K) (Z : Matrix (I ⊕ T) J K)
    (d : a.Fresh) (j : J) :
    cut a.now (a.seed Y) d.val j + (a.part Y*a.right Z) d.val j = 0 := by
  simp [cut_apply,seed_new,Matrix.mul_apply,part_new]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq T]

theorem formula (h : a.Modified Y Z) :
    a.seed Y + a.left Y * a.rows Z = a.target Z := by
  rw [left,rows,fromCols_mul_fromRows,fromCols_mul_fromRows,
    ←add_assoc,←add_assoc,a.erased]
  ext i j
  obtain ⟨i,rfl⟩ := a.exchange.surjective i
  cases i with
  | inl i =>
    rw [exchange_old,Matrix.add_apply,Matrix.add_apply,a.place_old,add_zero,a.modified_old h]
  | inr d =>
    rw [exchange_new,Matrix.add_apply,Matrix.add_apply,a.modified_new,a.place_new,zero_add]

end Rank2.Forest.Space.Turn
