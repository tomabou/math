import Rank2.Internal.ExchangeDiagonal

/-! The last affine coefficient follows from the two- and three-step
nonedge identities. Both directions are needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

namespace Diagonal
open Rank2.Prime (sigma third fourth)
variable {a b : K}
variable (d : Diagonal W Z t x a b) (h : Match W Z t)
include d h

theorem front (hi : Far W i t) (f : Edge W j t) (e : Edge W i j) :
    lead W Z t b i = lead W Z t b j := by
  have hj := h.old.prime.ne f
  have hw := h.old.third_zero hi.2 e f
  have hz := h.rigid.third_zero (h.no hi.2) (h.edge e) (h.edge f)
  have hp := Rank2.Prime.eq_two e (h.old.first_zero hi.2 j)
  rw [third,d.sigma_in h hi hj,d.r hj,h.P_fixed hi.1 hj,h.Q_fixed hi.1 hj] at hz
  unfold third at hw
  unfold lead
  linear_combination hz - hw + b * hp

theorem rear (hi : Far W i t) (f : Edge W j t) (e : Edge W i j) :
    follow W Z t b i = follow W Z t b j := by
  have hp := h.old.prime
  have hj := hp.ne f
  have h₁ := h.old.standard.noEdge hi.2
  have hw := h.old.third_zero h₁ (hp.symm f) (hp.symm e)
  have hz := h.rigid.third_zero (h.no h₁) (h.edge (hp.symm f)) (h.edge (hp.symm e))
  have he := Rank2.Prime.scale_sigma (hp.symm f) i
  rw [third,d.sigma_out h hi.1 hj,d.p' hj,h.R_fixed hj hi.1,h.Q_fixed hj hi.1] at hz
  rw [h.old.standard.swap j t] at he
  unfold third at hw
  unfold follow
  linear_combination hw - hz + b * he

theorem through (e : Edge W i t) (f : Edge W j t) (hn : H W i j = 0) :
    lead W Z t b i = lead W Z t b j := by
  have hp := h.old.prime
  have hi := hp.ne e
  have hj := hp.ne f
  have hw := h.old.third_zero hn e (hp.symm f)
  have hz := h.rigid.third_zero (h.no hn) (h.edge e) (h.edge (hp.symm f))
  rw [third,d.p hi,d.r' hj,h.Q_fixed hi hj,add_sub_add_right_eq_sub,←mul_sub,←mul_assoc,
    d.sigma_through h e hj,h.new.standard.opposite (h.edge f),h.old.standard.reverse (hp.symm f)] at hz
  rw [third,h.old.standard.opposite f,h.old.standard.reverse (hp.symm f)] at hw
  unfold lead
  linear_combination hw - hz

theorem via (e : Edge W k t) (hi : Far W i t) (hj : Far W j t) (f : Edge W i j)
    (hn : H W i k = 0) :
    lead W Z t b i = lead W Z t b j ∧ follow W Z t b i = follow W Z t b j := by
  have hp := h.old.prime
  have hk := hp.ne e
  have hi' := h.old.standard.noEdge hi.2
  have hj' := h.old.standard.noEdge hj.2
  have hc := h.old.components hi' hj' f
  constructor
  · have hw := h.old.fourth_zero hi.2 f e hn hj.2
    have hz := h.rigid.fourth_zero (h.no hi.2) (h.edge f) (h.edge e) (h.no hn) (h.no hj.2)
    rw [fourth,d.sigma_in h hi hj.1,h.Q_fixed hi.1 hk,h.Q_fixed hj.1 hk,h.R_fixed hj.1 hk,
      d.r hj.1,hj.2,mul_zero,add_zero] at hz
    unfold fourth at hw
    rw [lead,lead,hc.1]
    linear_combination hz - hw
  have hw := h.old.fourth_zero hi' (hp.symm e) (hp.symm f) hj' (h.old.standard.noEdge hn)
  have hz := h.rigid.fourth_zero (h.no hi') (h.edge (hp.symm e)) (h.edge (hp.symm f))
    (h.no hj') (h.no (h.old.standard.noEdge hn))
  rw [fourth,d.sigma_out h hi.1 hk,h.Q_fixed hk hi.1,h.Q_fixed hk hj.1,
    h.R_fixed hk hi.1,h.R_fixed hk hj.1] at hz
  unfold fourth at hw
  rw [follow,follow,hc.2]
  linear_combination hw - hz

theorem far (hi : Far W i t) (hj : Far W j t) (f : Edge W i j) :
    lead W Z t b i = lead W Z t b j ∧ follow W Z t b i = follow W Z t b j := by
  have hp := h.old.prime
  obtain ⟨k,e'⟩ := hp.has t
  have e := hp.symm e'
  by_cases a : H W i k = 0
  · exact d.via h e hi hj f a
  by_cases c : H W j k = 0
  · have ht := d.via h e hj hi (hp.symm f) c
    exact ⟨ht.1.symm,ht.2.symm⟩
  exact ⟨(d.front h hi e a).trans (d.front h hj e c).symm,
    (d.rear h hi e a).trans (d.rear h hj e c).symm⟩

end Diagonal
end Rank2.Internal.Exchange
