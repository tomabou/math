import Rank2.Prime.NumericPair

/-! The scalar ratios use only the line and wedge tests on the two tables. -/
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
open Bridge
variable {y z : K} {T : Mid m K}

structure Rich (W : Cells m K) : Prop where
  standard : Standard W
  full : Full W
  prime : Naji.Prime (Edge W)
  straight : Straight W
  angles : Angles W

open Pulse
open scoped Classical

theorem spread_angle (hw : Rich W)
    (e : Edge W i k) (f : Edge W j k) (hn : Far W i j) :
    H W k i * gap W j i = -(H W k j * gap W i j) := by
  rw [hw.standard.swap i k,hw.standard.swap j k]
  have hh : H W i k * gap W j i + H W j k * gap W i j = 0 :=
    hw.angles hn e f
  linear_combination -hh

theorem homogeneous (hw : Rich W) (hz : Rich Z)
    (hf : Full W) (hf' : Full Z) (he : Edge W = Edge Z) :
    Naji.Eqns (Edge W) (rate W Z) 0 := by
  have h := hw.standard
  have h' := hz.standard
  refine ⟨?_,?_,?_⟩
  · intro i j e
    have f : Edge Z i j := he ▸ e
    apply sub_eq_zero.mpr
    apply injective K
    rw [onEdge e f,onEdge (h.back e) (h'.back f),h.swap i j,h'.swap i j,neg_div_neg_eq]
  · intro i j k e hi hj
    have f : Edge Z j k := he ▸ e
    have hn : Far W i j := ⟨fun eq => hj (eq ▸ e),not_not.mp hi⟩
    have hm : Far W i k := ⟨fun eq => hi (eq ▸ h.back e),not_not.mp hj⟩
    rw [rate,rate,ite_eq_right hi,ite_eq_right hj,hw.straight.ext hn hm e,
      hz.straight.ext (far_eq he ▸ hn) (far_eq he ▸ hm) f]
  intro i j k ne no e f
  have hn : Far W i j := ⟨ne,not_not.mp no⟩
  have hn' : Far Z i j := far_eq he ▸ hn
  have e' : Edge Z i k := he ▸ e
  have f' : Edge Z j k := he ▸ f
  have hr : rate W Z k i + rate W Z j i = rate W Z k j + rate W Z i j := by
    apply injective K
    rw [read_sum,read_sum,onEdge (h.back e) (h'.back e'),onEdge (h.back f) (h'.back f'),
      offEdge hf hf' hn hn',offEdge hf hf' (transpose_far h hn) (transpose_far h' hn'),
      div_mul_div_comm,div_mul_div_comm,spread_angle hw e f hn,spread_angle hz e' f' hn',neg_div_neg_eq]
  linear_combination (norm := abel) hr

theorem rates (hw : Rich W) (hz : Rich Z)
    (hf : Full W) (hf' : Full Z) (he : Edge W = Edge Z) (hp : Naji.Prime (Edge W)) :
    ∃ r c, Rates W Z r c := by
  obtain ⟨r,c,off,on⟩ := Naji.homogeneous hp (homogeneous hw hz hf hf' he)
  refine ⟨fun i => Pulse.read (r i),Pulse.read c,fun _ => nz _,nz _,?_,?_⟩
  · intro i j hn
    rw [←off i j hn.1 (fun e => e hn.2),offEdge hf hf' hn (far_eq he ▸ hn),
      div_mul_cancel₀ _ (hf hn)]
  intro i j e
  rw [←read_sum,←read_sum,←on i j e,onEdge e (he ▸ e),div_mul_cancel₀ _ e]


end Numeric

end Rank2.Prime
