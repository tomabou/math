import Rank2.Internal.PulseNear
import Rank2.Prime.Three

/-! A common neighbor does not change the two defects on a locked nonedge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean first path Silent Locked)
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G : Frames m K} {f : Fin m → Row K}

theorem leftEq (hw : Silent W (Support.all m)) (e : Edge W i k) (e' : Edge W j k)
    (hd : Locked W i j) :
    (snk : Row K) * W k i * W i j + (snk : Row K) * W i k * W k j =
    R W i j • ((snk : Row K) * W k j) + (W i k).det • (snk : Row K) := by
  have h := hw.standard
  have hn := h.absent hd
  ext t p
  fin_cases p
  · have hf := hw.first_zero rfl rfl rfl hd (k := k)
    simp [snk, Matrix.mul_apply,Fin.sum_univ_two]
    change W k i 1 0 * W i j 0 0 + W k i 1 1 * W i j 1 0 +
      (W i k 1 0 * W k j 0 0 + W i k 1 1 * W k j 1 0) = R W i j * W k j 1 0
    rw [h.skew i k,show W i j 1 0 = 0 from hn]
    unfold first P H R at *
    linear_combination hf
  · have he := hw.third_zero rfl rfl rfl hd e (h.back e')
    have hg := Rank2.Prime.scale_sigma e j
    simp [snk,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
    rw [h.skew i k,h.rev k i (h.back e)]
    unfold Rank2.Prime.third at he
    unfold P H Q R at *
    linear_combination -W i k 1 0 * he - (W i k 0 0 - W k j 1 1) * hg

theorem rightEq (hw : Silent W (Support.all m)) (e : Edge W i k) (e' : Edge W j k)
    (hd : Locked W i j) :
    W j i * W i k * (src : Col K) + W j k * W k i * (src : Col K) =
    P W j i • (W j k * src) + (W i k).det • src := by
  have h := hw.standard
  have hn := h.absent hd.symm
  ext p t
  fin_cases p
  · have he := hw.third_zero rfl rfl rfl hd.symm e' (h.back e)
    have hg := Rank2.Prime.eq_two e' (hw.first_zero rfl rfl rfl hd.symm)
    simp [src,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
    rw [h.skew i k,h.rev i k e]
    rw [Rank2.Prime.third,h.opposite e,h.reverse (h.back e)] at he
    rw [h.swap i k] at hg
    unfold P H Q at *
    linear_combination W i k 1 0 * he - (W i k 0 0 - W j k 0 0) * hg
  · have hf := hw.first_zero rfl rfl rfl hd.symm (k := k)
    simp [src, Matrix.mul_apply,Fin.sum_univ_two]
    rw [h.skew i k,show W j i 1 0 = 0 from hn,h.rev j k e']
    rw [first,h.swap i k,h.reverse e'] at hf
    unfold P H R at *
    linear_combination hf

theorem nearL (hw : Silent W (Support.all m)) (e : Edge W i k) (e' : Edge W j k)
    (hd : Locked W i j) :
    endL W k s i * moved W k s i j = (R W i j + s * (W i k).det) • endL W k s j := by
  rw [moved,Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc,into hw.standard e,
    endL,endL,Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,
    to_snk (hw.standard.absent hd),
    eq_sub_of_add_eq (leftEq hw e e' hd)]
  module

theorem nearR (hw : Silent W (Support.all m)) (e : Edge W i k) (e' : Edge W j k)
    (hd : Locked W i j) :
    moved W k s j i * endR W k s i = (P W j i + s * (W i k).det) • endR W k s j := by
  rw [moved,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,from_ hw.standard e,
    endR,endR,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,
    to_src (hw.standard.absent hd.symm),←Matrix.mul_assoc,←Matrix.mul_assoc,
    eq_sub_of_add_eq (rightEq hw e e' hd)]
  module

theorem Model.near (hm : Model W Z k s u) (hw : Silent W (Support.all m))
    (e : Edge W i k) (e' : Edge W j k) (hd : Locked W i j) :
    gap (clean Z) i j = gap W i j := by
  obtain ⟨F,G,f,h⟩ := hm
  have hL : endL W k s i * moved W k s i i =
      (P W i i + s * (W i k).det) • endL W k s i := by
    rw [pulse_diag hw.standard e,Matrix.mul_smul,Matrix.mul_one]
  have hR : moved W k s i i * endR W k s i =
      (P W i i + s * (W i k).det) • endR W k s i := by
    rw [pulse_diag hw.standard e,Matrix.smul_mul,Matrix.one_mul]
  rw [h.read_gap (nearL hw e e' hd) (nearR hw e e' hd) hL hR,gap]
  ring

end Rank2.Internal.Pulse
