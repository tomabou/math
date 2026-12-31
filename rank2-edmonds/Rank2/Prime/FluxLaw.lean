import Rank2.Prime.Flux

/-! When all inactive columns are cleared, the local equations suffice for global cancellation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def Clear (W : Cells m K) := ∀ ⦃i j⦄, ¬ Positive W j → i ≠ j → P W i j = 0
def First (W : Cells m K) := ∀ ⦃i j k⦄, Far W i j → first W i j k = 0

theorem inactive (hj : ¬Positive W j) (i : Fin m) : R W j i = P W i j :=
  sub_eq_zero.mp (Classical.byContradiction (fun h => hj ⟨i,h⟩))

theorem Standard.first_diag (hs : Standard W) (i k : Fin m) : first W i i k = 0 := by
  by_cases e : Edge W i k
  · rw [first,hs.swap i k,hs.same i,hs.reverse e]
    ring
  have h : H W i k = 0 := not_not.mp e
  simp [first,h,hs.noEdge h]

theorem Half.absent (hp : Half W) (hi : ¬Positive W i) (hj : ¬Positive W j) :
    H W i j = 0 := by by_contra h; exact hj (hp.alt h hi)

theorem Clear.entry (hc : Clear W) (hk : ¬Positive W k) (i : Fin m) :
    P W i k = if i = k then P W k k else 0 := by
  by_cases e : i = k
  · simp [e]
  · rw [ite_eq_right e,hc hk e]

theorem Clear.identity (hc : Clear W) (h : Standard W) (hs : Half W) (hf : First W)
    (hk : ¬Positive W k) (i j : Fin m) :
    first W i j k = (if j = k then H W i k * P W k k else 0) +
      (if i = k then H W k j * P W k k else 0) := by
  by_cases ei : i = k
  · subst i
    rw [first,h.diag,zero_mul,zero_add,inactive hk k,inactive hk j,hc.entry hk j,ite_eq_left rfl]
    by_cases ej : j = k <;> simp [ej,h.diag]
  by_cases ej : j = k
  · subst j
    rw [first,h.diag,zero_mul,add_zero,hc hk ei,sub_zero,ite_eq_left rfl,ite_eq_right ei,add_zero]
  rw [ite_eq_right ej,ite_eq_right ei,add_zero]
  by_cases e : i = j
  · subst j; exact h.first_diag _ _
  by_cases he : Edge W i j
  · by_cases hi : Positive W i
    · have hj := hs.apart he hi
      rw [first,hc hj (Ne.symm ej),hc hj e,sub_zero,mul_zero,hs.absent hk hj,zero_mul,add_zero]
    rw [first,hs.absent hi hk,zero_mul,inactive hi,inactive hi,hc hi (Ne.symm ei),
      hc hi (Ne.symm e),sub_zero,mul_zero,add_zero]
  exact hf ⟨e,not_not.mp he⟩

namespace Bilinear
variable {v w y : Fin m → K}

theorem shift (h : Standard W) (hs : Half W) (hc : Clear W) (hf : First W)
    (hk : ¬Positive W k) (v w : Fin m → K) :
    ∑ i, ∑ j, term W v w i j k = P W k k * Flux W v w k := by
  have ht (i j) : term W v w i j k =
      (if j = k then H W i k * P W k k * w i * v k else 0) +
      (if i = k then H W k j * P W k k * w k * v j else 0) := by
    rw [term,hc.identity h hs hf hk]
    by_cases ei : i = k <;> by_cases ej : j = k <;> simp [ei,ej,h.diag]
  simp_rw [ht,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i = k then H W k j * P W k k * w k * v j else 0)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Flux,←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.swap i k]
  ring

theorem cancel (h : Standard W) (hs : Half W) (hc : Clear W) (hf : First W)
    (hn : ∀ i, 1 - x i * P W i i ≠ 0)
    (hv : Primal W x v) (hw : Dual W x w) (hy : Forced W x v y) :
    ∑ i, y i = 0 := by
  classical
  rw [duality hw hy,sum_flux h hs]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : Positive W k
  · rw [ite_eq_left hk]
  rw [ite_eq_right hk]
  have hl := law h hv hw k
  rw [shift h hs hc hf hk] at hl
  exact (mul_eq_zero.mp (show (1-x k * P W k k) * Flux W v w k = 0 by
    rw [sub_mul,one_mul,mul_assoc]; exact sub_eq_zero.mpr hl)).resolve_left (hn k)

end Bilinear

end Rank2.Prime
