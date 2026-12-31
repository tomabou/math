import Rank2.Large.Tags
import Rank2.Large.ShiftGap

/-! A certified choice of the two supports and bookkeeping for the discarded coordinates. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S : Finset (Fin m)}


open Assemble

structure Named (m r : ℕ) where
  data : Result (r^8) (Line m)
  marks : Trial.Label m (Fin (data.c+1))

namespace Named
variable {L : Matrix I (Line m) K} {a : Named m r}

abbrev Blocks (a : Named m r) := Fin (a.data.c+1)
def W (a : Named m r) := a.marks.S
def F (a : Named m r) := a.data.fixed
def A (a : Named m r) := a.data.inner

def Fit (a : Named m r) := a.data.key < (r^8)^2
instance (a : Named m r) : Decidable a.Fit := inferInstanceAs (Decidable (_ < (_:ℕ)))

structure Valid (a : Named m r) (L : Matrix I (Line m) K) (S : Finset (Fin m)) : Prop where
  data : a.data.Valid (cols L) (coords S)
  marks : Covers a.data.thin a.marks

theorem slots (ha : a.Fit) : a.data.c+1 ≤ 3*r^16 := by
  unfold Fit at ha
  unfold Result.c
  rw [← pow_mul, show 8*2=16 by decide] at ha ⊢
  omega

omit [DecidableEq I] [DecidableEq J] in
theorem layout (ha : a.Fit) (hi : Fintype.card I ≤ 4*width m)
    (hj : Fintype.card J ≤ 4*width m) : Trial.Layout m r I J a.Blocks :=
  ⟨hi,hj,Fintype.card_pos,(Fintype.card_fin _).le.trans (slots ha)⟩

theorem inner_size (a : Named m r) : Fintype.card a.A ≤ 4*width m := by
  rw [Fintype.card_coe]
  apply (card_le_univ a.A).trans
  rw [line_size,Nat.mul_comm]
  exact Nat.mul_le_mul (by decide) (Nat.le_add_left ..)

omit [DecidableEq I] [DecidableEq K] in
theorem Valid.fits (ha : a.Valid L S) : a.Fit := ha.data.bound

omit [DecidableEq I] [DecidableEq K] in
theorem Valid.sub (ha : a.Valid L S) : a.W ⊆ S := ha.marks.sub ha.data.parts

omit [DecidableEq I] [DecidableEq K] in
theorem Valid.good (ha : a.Valid L S) : (cols L).Good a.F := ha.data.parts.first_good

omit [DecidableEq I] [DecidableEq K] in
theorem Valid.fixed_card (ha : a.Valid L S) (hr : 1 ≤ r) (hm : m ≤ r^3200) :
    a.F.card ≤ 2*(r^8)^398 + Paint.error (r^8) := by
  have hc : (coords S).card ≤ 2*(r^8)^400 := by
    apply (card_le_univ _).trans
    rw [line_size,Nat.mul_comm,← pow_mul]
    exact Nat.mul_le_mul_left _ hm
  exact (show (cols L).r a.F = a.F.card from ha.good).ge.trans
    (((cols L).mono ha.data.parts.first_le).trans (ha.data.rank (pow_pos hr _) hc))

omit [DecidableEq I] [DecidableEq K] in
theorem Valid.dropped (ha : a.Valid L S) :
    ((coords S \ coords a.W) \ a.A).card ≤ widthLimit (r^8) + 2*Paint.error (r^8) := by
  have hsub : ((coords S \ coords a.W) \ a.A) ⊆
      (a.data.outer \ a.A) ∪ ((coords S \ a.data.outer) \ used a.data.thin) := by
    intro i hi
    have h := mem_sdiff.mp hi
    obtain ⟨hs,hw⟩ := mem_sdiff.mp h.1
    by_cases hb : i ∈ a.data.outer
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,h.2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hs,hb⟩,fun hu => hw (ha.marks.covers hu)⟩)
  refine (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add ha.data.narrow ?_))
  erw [card_sdiff_of_subset ha.data.parts.dp.used_sub,ha.data.parts.dp.used_eq]
  exact Nat.sub_le_iff_le_add'.mpr ha.data.parts.dl

end Named
end Rank2.Large.Batch
