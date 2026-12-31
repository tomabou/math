import Rank2.Internal.ExchangeType

/-! A single-representative exchange in the full type. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

structure Scale (W Z : Cells m K) (t : Fin m) (a : K) : Prop where
  nz : a ≠ 0
  edge : ∀ i, H Z i t = a * H W i t
  out : ∀ i, gap Z t i = a * gap W t i
  into : ∀ i, gap Z i t = gap W i t

theorem Scale.reverse {a} (h : Scale W Z t a) (hw : Standard W) (hz : Standard Z) (i) :
    H Z t i = a * H W t i := by
  rw [hz.swap i t,hw.swap i t,h.edge,mul_neg]

theorem two_away (hp : Naji.Prime (Edge W)) (i t : Fin m) :
    ∃ j k, j ≠ i ∧ j ≠ t ∧ k ≠ i ∧ k ≠ t ∧ Edge W j k := by
  by_contra he
  have hs (j) (hji : j ≠ i) (hjt : j ≠ t) (k) : Edge W j k ↔ k = i ∨ k = t := by
    have h (k) (e : Edge W j k) : k = i ∨ k = t := by
      by_contra! h'
      exact he ⟨j,k,hji,hjt,h'.1,h'.2,e⟩
    obtain ⟨_,a,b⟩ := hp.saturated j i t hji hjt h
    exact ⟨h k,by rintro (rfl|rfl) <;> assumption⟩
  obtain ⟨j,k,l,hj,hk,hl,hjk,hkl,hjl⟩ := any_four hp t
  have hh (u v) (hu : u ≠ i) (hv : v ≠ i) (hu' : u ≠ t) (hv' : v ≠ t)
      (h : u ≠ v) : False := by
    apply hp.twin h
    intro y _ _
    rw [hs u hu hu',hs v hv hv']
  by_cases hji : j = i
  · subst j; exact hh k l hjk.symm hjl.symm hk hl hkl
  by_cases hki : k = i
  · subst k; exact hh j l hji hkl.symm hj hl hjl
  exact hh j k hji hki hj hk hjk

namespace Match
variable {r : Fin m → K} {v : K} (h : Match W Z t)
include h

theorem rate_product (hr : Pulse.Rates W Z r v) (hi : i ≠ t) (hj : j ≠ t)
    (e : Edge W i j) : r i * r j * v = 1 := by
  apply mul_right_cancel₀ e
  rw [←hr.edge e,h.H_fixed hi hj,one_mul]

theorem rate_pin (hr : Pulse.Rates W Z r v) (hf : Full W)
    (hi : i ≠ t) (hj : j ≠ t) (hn : Far W i j) : r i = 1 := by
  apply mul_right_cancel₀ (hf hn)
  rw [←hr.far hn,h.gap_fixed hi hj,one_mul]

theorem rate_one (hr : Pulse.Rates W Z r v) (hf : Full W)
    (hi : i ≠ t) : r i = 1 := by
  by_contra hu
  have hp := h.old.prime
  have hall (j) (hji : j ≠ i) (hjt : j ≠ t) : Edge W i j :=
    fun e => hu (h.rate_pin hr hf hi hjt ⟨hji.symm,e⟩)
  obtain ⟨p,q,hp',hq,hn⟩ := off_far hp t
  have h₁ := h.rate_pin hr hf hp' hq hn
  have hpi : p ≠ i := fun e => hu (e ▸ h₁)
  have h₂ := h.rate_product hr hi hp' (hall p hpi hp')
  rw [h₁,mul_one] at h₂
  have ha (j) (hji : j ≠ i) (hjt : j ≠ t) : r j = 1 := by
    have hb := h.rate_product hr hi hjt (hall j hji hjt)
    rw [mul_right_comm,h₂,one_mul] at hb; exact hb
  obtain ⟨j,k,hji,hjt,hki,hkt,e⟩ := two_away hp i t
  have hb := h.rate_product hr hjt hkt e
  rw [ha j hji hjt,ha k hki hkt,one_mul,one_mul] at hb
  rw [hb,mul_one] at h₂
  exact hu h₂

theorem common_one (hr : Pulse.Rates W Z r v) (hf : Full W) : v = 1 := by
  have hp := h.old.prime
  obtain ⟨i,e⟩ := hp.has t
  obtain ⟨j,_,hj,g⟩ := hp.other i t (hp.ne e).symm
  have hh := h.rate_product hr (hp.ne e).symm hj g
  rwa [h.rate_one hr hf (hp.ne e).symm,h.rate_one hr hf hj,one_mul,one_mul] at hh

theorem full_scale (hf : Full W) : ∃ a, Scale W Z t a := by
  obtain ⟨r,v,hr⟩ := Pulse.rates h.old.silent h.new hf (h.full hf) h.same.symm h.old.prime
  have hv := h.common_one hr hf
  subst v
  refine ⟨r t,hr.pos t,?_,?_,?_⟩
  · intro j
    by_cases e : H W j t = 0
    · rw [h.no e,e,mul_zero]
    rw [hr.edge e,h.rate_one hr hf (h.old.prime.ne e),one_mul,mul_one]
  · intro j
    by_cases e : gap W t j = 0
    · have e' : gap Z t j = 0 := by
        by_contra hn
        exact hf (h.symm.far (h.new.standard.far hn)) e
      rw [e',e,mul_zero]
    exact hr.far (h.old.standard.far e)
  intro j
  by_cases e : gap W j t = 0
  · have e' : gap Z j t = 0 := by
      by_contra hn
      exact hf (h.symm.far (h.new.standard.far hn)) e
    rw [e',e]
  have hn := h.old.standard.far e
  rw [hr.far hn,h.rate_one hr hf hn.1,one_mul]

end Match
end Rank2.Internal.Exchange
