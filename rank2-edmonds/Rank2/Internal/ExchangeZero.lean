import Rank2.Internal.ExchangeFull

/-! Exchanging a representative on the zero side of a bipartite prime bag. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

def amount (W Z : Cells m K) (t i : Fin m) := H Z i t / H W i t

namespace Match
variable (h : Match W Z t)
include h

theorem amount_ne (e : Edge W i t) : amount W Z t i ≠ 0 := div_ne_zero (h.edge e) e

theorem amount_eq (e : Edge W i t) :
    H Z i t = amount W Z t i * H W i t := (div_mul_cancel₀ _ e).symm

theorem amount_rev (e : Edge W i t) :
    H Z t i = amount W Z t i * H W t i := by
  rw [h.new.standard.swap i t,h.old.standard.swap i t,h.amount_eq e,mul_neg]

theorem pinned (hi : Far W i t) (e : Edge W j t) (hn : H W i j = 0) :
    gap Z i t = gap W i t := by
  rw [h.new.line_eq rfl rfl rfl (h.no hi.2) (h.no hn) (h.edge (h.old.standard.back e)),
    h.gap_fixed hi.1 (h.old.prime.ne e),
    h.old.silent.line_eq rfl rfl rfl hi.2 hn (h.old.standard.back e)]

theorem base_zero (hs : Half W) (hi : ¬ Positive W i) (j) :
    gap Z i j = 0 ∧ gap W i j = 0 := by
  have hu : ¬Positive Z i := by rw [h.colors hs]; exact hi
  exact ⟨by by_contra e; exact hu ⟨j,e⟩,by by_contra e; exact hi ⟨j,e⟩⟩

theorem fixed_gap (hi : ¬Far W i j) : gap Z i j = 0 ∧ gap W i j = 0 := by
  exact ⟨by by_contra e; exact hi (h.symm.far (h.new.standard.far e)),
    by by_contra e; exact hi (h.old.standard.far e)⟩

theorem zero_equal (hs : Half W) (ht : ¬Positive W t) (e : Edge W i t) (f : Edge W j t) :
    amount W Z t i = amount W Z t j := by
  by_cases he : i = j
  · rw [he]
  have hp := h.old.prime
  have h₁ := Pulse.independent hs e f
  have h₂ := hs.on ⟨he,h₁⟩ ((hs.separated e).mpr ht)
  have a := h.old.silent.angle_zero rfl rfl rfl h₁ e f
  have b := h.new.angle_zero rfl rfl rfl (h.no h₁) (h.edge e) (h.edge f)
  rw [Rank2.Prime.angle,h.gap_fixed (hp.ne e) (hp.ne f),h.gap_fixed (hp.ne f) (hp.ne e),
    h.amount_eq e,h.amount_eq f] at b
  apply mul_right_cancel₀ (mul_ne_zero f h₂)
  unfold Rank2.Prime.angle at a
  linear_combination amount W Z t i*a-b

theorem zero_scale (hs : Half W) (ht : ¬Positive W t) : ∃ a, Scale W Z t a := by
  have hp := h.old.prime
  obtain ⟨j,e'⟩ := hp.has t
  have e := hp.symm e'
  refine ⟨_,h.amount_ne e,?_,?_,?_⟩
  · intro i
    by_cases hi : H W i t = 0
    · rw [hi,h.no hi,mul_zero]
    rw [h.amount_eq hi,h.zero_equal hs ht hi e]
  · intro i
    obtain ⟨a,b⟩ := h.base_zero hs ht i
    rw [a,b,mul_zero]
  intro i
  by_cases hi : Far W i t
  · by_cases hu : Positive W i
    · apply h.pinned hi e
      by_contra g
      exact (hs.separated g).mp hu ((hs.separated e).mpr ht)
    obtain ⟨a,b⟩ := h.base_zero hs hu t
    rw [a,b]
  obtain ⟨a,b⟩ := h.fixed_gap hi
  rw [a,b]

end Match
end Rank2.Internal.Exchange
