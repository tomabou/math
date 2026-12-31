import Rank2.Prime.Events

/-! Opening and closing the same chord multiply the running scalar by reciprocal factors. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Chord
open scoped Classical
variable {m : ℕ} {K : Type} [Field K] {w : Fin m × Bool → ℕ}
    {E : Fin m → Fin m → Prop} {r d x v y : Fin m → K} {c : K}
    {i j k l : Fin m} {W : Cells m K}

theorem advance {x a b e F : K} (hd : 1-x*a ≠ 0)
    (he : e = x*((a-b)*F + a*e)) : F+e = F*((1-x*b)/(1-x*a)) := by
  rw [←mul_div_assoc,eq_div_iff hd]
  linear_combination he

def ratio (r d x : Fin m → K) (j : Fin m × Bool) :=
  let U := 1 - x j.1 * (d j.1 + r j.1)
  let V := 1 - x j.1 * d j.1
  if j.2 then V/U else U/V

theorem proceed (hw : Naji.Word E w) (hc : c ≠ 0) (h : Fits (table w r d c) x v y)
    (hd : ∀ i, 1-x i * d i ≠ 0) (hr : ∀ i, 1-x i * (d i+r i) ≠ 0)
    (j : Fin m × Bool) :
    level w r c v y (w j) + event r c v y j =
      level w r c v y (w j) * ratio r d x j := by
  rcases j with ⟨i,_|_⟩
  · have he := h.fst i
    have hf := h.snd i
    have ht := Finset.sum_congr (show (Finset.univ : Finset (Fin m)) = Finset.univ from rfl)
      (fun j _ => at_right hw r d hc v y i j)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] at ht
    unfold right at ht
    rw [Finset.sum_add_distrib] at he hf
    apply advance (hd i)
    rw [level_eq]
    simp only [event,Bool.false_eq_true,ite_false]
    linear_combination c*hf-r i*he+x i*ht
  · have he := h.fst i
    simp_rw [at_left hw] at he
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at he
    unfold left at he
    apply advance (hr i)
    rw [level_eq]
    simp only [event,ite_true]
    linear_combination r i * he

theorem ratio_one (hd : ∀ i, 1-x i * d i ≠ 0) (hr : ∀ i, 1-x i * (d i+r i) ≠ 0) :
    ∏ j, ratio r d x j = 1 := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro i _
  rw [Fintype.prod_bool]
  simp only [ratio,ite_true,Bool.false_eq_true,ite_false]
  have ha := hd i
  have hb := hr i
  field_simp

theorem sum_event (r v y : Fin m → K) (c : K) :
    ∑ j, event r c v y j = c * ∑ i, y i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [event]

theorem cancel (hw : Naji.Word E w) (hc : c ≠ 0) (h : Fits (table w r d c) x v y)
    (hd : ∀ i, 1-x i * d i ≠ 0) (hr : ∀ i, 1-x i * (d i+r i) ≠ 0) :
    ∑ i, y i = 0 := by
  have ht := update_product Finset.univ w hw.inj (event r c v y) (ratio r d x)
    (base r v) (fun j _ => proceed hw hc h hd hr j)
  rw [ratio_one hd hr,mul_one,sum_event,add_eq_left] at ht
  exact (mul_eq_zero.mp ht).resolve_left hc

end Chord

end Rank2.Prime
