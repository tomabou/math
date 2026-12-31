import Rank2.Prime.NumericPair

/-! The near-neighbor comparison needs silence only on the triangle being used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
namespace Numeric
open Rank2.Internal.Cut (src snk)

variable {y z : K} {T : Mid m K}

open Pulse
open Rank2.Internal.Cut (Col Row)

theorem leftEq (hw : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true) (e : Edge W i k) (e' : Edge W j k)
    (hd : Locked W i j) :
    (snk : Row K) * W k i * W i j + (snk : Row K) * W i k * W k j =
    R W i j • ((snk : Row K) * W k j) + (W i k).det • (snk : Row K) := by
  have h := hw.standard
  have hn := h.absent hd
  ext t p
  fin_cases p
  · have hf := hw.first_zero hi hj hk hd (k := k)
    simp [snk, Matrix.mul_apply,Fin.sum_univ_two]
    change W k i 1 0 * W i j 0 0 + W k i 1 1 * W i j 1 0 +
      (W i k 1 0 * W k j 0 0 + W i k 1 1 * W k j 1 0) = R W i j * W k j 1 0
    rw [h.skew i k,show W i j 1 0 = 0 from hn]
    unfold first P H R at *
    linear_combination hf
  · have he := hw.third_zero hi hj hk hd e (h.back e')
    have hg := Rank2.Prime.scale_sigma e j
    simp [snk,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
    rw [h.skew i k,h.rev k i (h.back e)]
    unfold Rank2.Prime.third at he
    unfold P H Q R at *
    linear_combination -W i k 1 0 * he - (W i k 0 0 - W k j 1 1) * hg

theorem rightEq (hw : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true) (e : Edge W i k) (e' : Edge W j k)
    (hd : Locked W i j) :
    W j i * W i k * (src : Col K) + W j k * W k i * (src : Col K) =
    P W j i • (W j k * src) + (W i k).det • src := by
  have h := hw.standard
  have hn := h.absent hd.symm
  ext p t
  fin_cases p
  · have he := hw.third_zero hj hi hk hd.symm e' (h.back e)
    have hg := Rank2.Prime.eq_two e' (hw.first_zero hj hi hk hd.symm)
    simp [src,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
    rw [h.skew i k,h.rev i k e]
    rw [Rank2.Prime.third,h.opposite e,h.reverse (h.back e)] at he
    rw [h.swap i k] at hg
    unfold P H Q at *
    linear_combination W i k 1 0 * he - (W i k 0 0 - W j k 0 0) * hg
  · have hf := hw.first_zero hj hi hk hd.symm (k := k)
    simp [src, Matrix.mul_apply,Fin.sum_univ_two]
    rw [h.skew i k,show W j i 1 0 = 0 from hn,h.rev j k e']
    rw [first,h.swap i k,h.reverse e'] at hf
    unfold P H R at *
    linear_combination hf

theorem nearL (hw : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true) (e : Edge W i k) (e' : Edge W j k)
    (hd : Locked W i j) :
    endL W k y i * moved W k y i j = (R W i j + y * (W i k).det) • endL W k y j := by
  rw [moved,Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc,into hw.standard e,
    endL,endL,Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,
    to_snk (hw.standard.absent hd),
    eq_sub_of_add_eq (leftEq hw hi hj hk e e' hd)]
  module

theorem nearR (hw : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true) (e : Edge W i k) (e' : Edge W j k)
    (hd : Locked W i j) :
    moved W k y j i * endR W k y i = (P W j i + y * (W i k).det) • endR W k y j := by
  rw [moved,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,from_ hw.standard e,
    endR,endR,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,
    to_src (hw.standard.absent hd.symm),←Matrix.mul_assoc,←Matrix.mul_assoc,
    eq_sub_of_add_eq (rightEq hw hi hj hk e e' hd)]
  module

theorem near (hm : Model W Z k y z) (hw : Silent W s) (hi : s i = true) (hj : s j = true) (hk : s k = true)
    (e : Edge W i k) (e' : Edge W j k) (hd : Locked W i j) :
    gap (clean Z) i j = gap W i j := by
  obtain ⟨F,G,f,h⟩ := hm
  have hL : endL W k y i * moved W k y i i =
      (P W i i + y * (W i k).det) • endL W k y i := by
    rw [pulse_diag hw.standard e,Matrix.mul_smul,Matrix.mul_one]
  have hR : moved W k y i i * endR W k y i =
      (P W i i + y * (W i k).det) • endR W k y i := by
    rw [pulse_diag hw.standard e,Matrix.smul_mul,Matrix.one_mul]
  rw [h.read_gap (nearL hw hi hj hk e e' hd) (nearR hw hi hj hk e e' hd) hL hR,gap]
  ring


end Numeric

end Rank2.Prime
