import Rank2.Prime.Three

/-! The mixed coefficient at the two ends of a path or of two independent edges. No normalization of the central cell and no division by its interaction are needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def fourth (W : Cells m K) (i j k l : Fin m) :=
  Q W i j-Q W i l-Q W k j+Q W k l + sigma W i j k * (R W k j-R W k l)

set_option maxHeartbeats 1200000 in
theorem mixed_formula (hw : Standard W) (hi : Edge W i k) (hj : Edge W l j)
    (hij : H W i j = 0) (hil : H W i l = 0) (hkj : H W k j = 0)
    (hp : P W k j = P W i j) (hq : P W l i = P W j i)
    (hr : R W i l = R W i j) (hs : R W j k = R W j i) :
    second W i j k l + second W i j l k =
      H W i k * H W l j * fourth W i j k l +
      P W l j * first W i l k + R W i j * first W k j l +
      P W i j * first W l i k + R W i j * first W j k l := by
  simp only [second,path_eq,fourth,first,hw.swap i k,hw.swap l j,
    hw.swap k l,hij,hil,hkj,hw.noEdge hil,hw.noEdge hkj,
    hw.reverse (hw.back hi),hw.reverse (hw.back hj),hp,hq,hr,hs,
    zero_mul,mul_zero,add_zero,zero_add]
  linear_combination -H W l j * (R W k j-R W k l) * scale_sigma hi j

theorem Silent.fourth_zero (h : Silent W s)
    (h₁ : s i = true) (h₂ : s j = true) (h₃ : s k = true) (h₄ : s l = true)
    (hd : Locked W i j) (hi : Edge W i k) (hj : Edge W l j)
    (hil : H W i l = 0) (hkj : H W k j = 0)
    (hilk : first W i l k = 0) (hkji : first W k j l = 0)
    (hlik : first W l i k = 0) (hjkl : first W j k l = 0) :
    fourth W i j k l = 0 := by
  have hw := h.standard
  obtain ⟨hp,hs⟩ := h.components h₂ h₁ h₃ hd.symm (hw.noEdge hkj) hi
  obtain ⟨hq,hr⟩ := h.components h₁ h₂ h₄ hd hil (hw.back hj)
  have hv := h.mixed_zero h₁ h₂ h₃ h₄ hd
  rw [mixed_formula hw hi hj (hw.absent hd) hil hkj hp.symm hq.symm hr.symm hs.symm,
    hilk,hkji,hlik,hjkl] at hv
  simp only [mul_zero,add_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero hi hj)

end Rank2.Prime
