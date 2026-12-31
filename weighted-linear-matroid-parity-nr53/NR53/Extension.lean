import NR53.Weak
import NR53.Prefix

/-! Physical IDs for the zero-cost private pairs. The original indices
are a prefix. In a full basis all private pairs are present. -/
set_option autoImplicit false
namespace NR53
open Finset
namespace Extra
variable {p h : ℕ}

def encode (J : Selection p) (Z : Selection h) : Selection (p+h) :=
  (J.disjSum Z).map finSumFinEquiv.toEmbedding

theorem count (J : Selection p) (Z : Selection h) : (encode J Z).card = J.card + Z.card := by
  simp [encode]

def front (p h : ℕ) (L : Selection (p+h)) : Selection p :=
  (L.map finSumFinEquiv.symm.toEmbedding).toLeft

def back (p h : ℕ) (L : Selection (p+h)) : Selection h :=
  (L.map finSumFinEquiv.symm.toEmbedding).toRight

theorem recover (L : Selection (p+h)) :
    encode (front p h L) (back p h L) = L := by
  unfold front back encode
  rw [toLeft_disjSum_toRight]
  ext i; simp

@[simp] theorem mem_first (J : Selection p) (Z : Selection h) (j : Fin p) :
    Fin.castAdd h j ∈ encode J Z ↔ j ∈ J := by
  change finSumFinEquiv (Sum.inl j : Fin p ⊕ Fin h) ∈ _ ↔ _
  simp [encode]

@[simp] theorem mem_last (J : Selection p) (Z : Selection h) (j : Fin h) :
    Fin.natAdd p j ∈ encode J Z ↔ j ∈ Z := by
  change finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin h) ∈ _ ↔ _
  simp [encode]

theorem front_iff (L : Selection (p+h)) (j : Fin p) :
    j ∈ front p h L ↔ Fin.castAdd h j ∈ L := by
  exact (mem_first (front p h L) (back p h L) j).symm.trans (by rw [recover])

theorem back_iff (L : Selection (p+h)) (j : Fin h) :
    j ∈ back p h L ↔ Fin.natAdd p j ∈ L := by
  exact (mem_last (front p h L) (back p h L) j).symm.trans (by rw [recover])

def pay (h : ℕ) (w : Fin p → ℤ) (i : Fin (p+h)) :=
  if hi : i.val < p then w ⟨i.val,hi⟩ else 0

@[simp] theorem pay_first (w : Fin p → ℤ) (j : Fin p) :
    pay h w (Fin.castAdd h j) = w j := by simp [pay,j.isLt]

@[simp] theorem pay_last (w : Fin p → ℤ) (j : Fin h) :
    pay h w (Fin.natAdd p j) = 0 := by simp [pay]

@[simp] theorem pay_zero (w : Fin p → ℤ) : pay 0 w = w := by
  funext i
  exact pay_first (h := 0) w i

@[simp] theorem encode_zero (J : Selection p) (Z : Selection 0) :
    encode J Z = J := by ext i; exact mem_first _ _ i

theorem pay_sum (w : Fin p → ℤ) (J : Selection p) (Z : Selection h) :
    cost (pay h w) (encode J Z) = cost w J := by
  rw [cost,encode,sum_map,sum_disjSum]
  change (∑ i ∈ J, pay h w (i.castAdd h)) + (∑ i ∈ Z, pay h w (Fin.natAdd p i)) = _
  simp [cost]

end Extra

variable {F : Type} [Field F] {r p h : ℕ}
  {A : Mat F r p} {D : Mat F (r+h+h) (p+h)}

def Extension (A : Mat F r p) (D : Mat F (r+h+h) (p+h)) : Prop :=
  ∀ (J : Selection p) (Z : Selection h),
    CompletePairs D (Extra.encode J Z) ↔ CompletePairs A J ∧ Z = univ

theorem trivial_extension (A : Mat F r p) : Extension (h := 0) A A := by
  intro J Z
  have u : Z = univ := by ext i; exact Fin.elim0 i
  rw [Extra.encode_zero,and_iff_left u]

theorem Extension.decode (x : Extension A D) {Y : Selection (p+h)}
    (y : CompletePairs D Y) : CompletePairs A (Extra.front p h Y) ∧
      Extra.back p h Y = univ := by
  exact (x _ _).mp (by rw [Extra.recover]; exact y)

end NR53
