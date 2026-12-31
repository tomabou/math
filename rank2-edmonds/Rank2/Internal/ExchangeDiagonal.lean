import Rank2.Internal.ExchangeSlopes

/-! The common affine coefficients and their action on the four blocks
sharing the exchanged row or column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

structure Diagonal (W Z : Cells m K) (t : Fin m) (x a b : K) extends Scale W Z t x where
  p : ∀ ⦃i⦄, i ≠ t → P Z i t = x*P W i t + a
  r : ∀ ⦃i⦄, i ≠ t → R Z i t = R W i t + b * H W i t
  p' : ∀ ⦃i⦄, i ≠ t → P Z t i = P W t i + b * H W i t
  r' : ∀ ⦃i⦄, i ≠ t → R Z t i = x*R W t i + a

theorem Match.diagonal (h : Match W Z t) : ∃ x a b, Diagonal W Z t x a b := by
  obtain ⟨x,hs⟩ := h.scale
  have hp := h.old.prime
  obtain ⟨j,e'⟩ := hp.has t
  have e := hp.symm e'
  let a := X W Z t x j
  let b := twist W Z t j
  have hl := h.labels hs
  have ha (i) (hi : i ≠ t) : X W Z t x i = a := hl.constant hp hi (hp.ne e)
  have hb (i) (hi : i ≠ t) : Y W Z t i = b * H W i t := by
    by_cases g : H W i t = 0
    · rw [h.far_Y hs ⟨hi,g⟩,g,mul_zero]
    rw [twist_eq g,hl.fixed g e (ha i hi)]
  refine ⟨x,a,b,hs,?_,?_,?_,?_⟩
  · intro i hi
    have he := ha i hi
    unfold X at he
    linear_combination he
  · intro i hi
    have he := hb i hi
    unfold Y at he
    linear_combination he
  · intro i hi; rw [hs.p i,hb i hi]
  · intro i hi; rw [hs.r i,ha i hi]

def lead (W Z : Cells m K) (t : Fin m) (b : K) (i : Fin m) :=
  Q Z i t - Q W i t - b * P W i t

def follow (W Z : Cells m K) (t : Fin m) (b : K) (i : Fin m) :=
  -(Q Z t i - Q W t i + b * R W t i)

namespace Match
variable (h : Match W Z t)
include h

theorem P_fixed (hi : i ≠ t) (hj : j ≠ t) : P Z i j = P W i j := by
  rw [P,h.fixed hi hj]; rfl

theorem Q_fixed (hi : i ≠ t) (hj : j ≠ t) : Q Z i j = Q W i j := by
  rw [Q,h.fixed hi hj]; rfl

theorem R_fixed (hi : i ≠ t) (hj : j ≠ t) : R Z i j = R W i j := by
  rw [R,h.fixed hi hj]; rfl

theorem flipped (e : Edge W i t) (b : K) : follow W Z t b i = lead W Z t b i := by
  rw [follow,lead,h.new.standard.opposite (h.edge e),h.old.standard.opposite e,
    h.old.standard.reverse (h.old.standard.back e)]
  ring

end Match

variable {a b : K}

namespace Diagonal
open Rank2.Prime (sigma)
variable (d : Diagonal W Z t x a b) (h : Match W Z t)
include d h

theorem sigma_in (hi : Far W i t) (hj : j ≠ t) : sigma Z i t j = sigma W i t j := by
  rw [sigma,sigma,d.r hi.1,hi.2,mul_zero,add_zero,h.R_fixed hi.1 hj,h.H_fixed hi.1 hj]

theorem sigma_out (hi : i ≠ t) (hj : j ≠ t) : sigma Z t i j = sigma W t i j := by
  rw [sigma,sigma,d.r' hi,d.r' hj,d.reverse h.old.standard h.new.standard,
    add_sub_add_right_eq_sub,← mul_sub,mul_div_mul_left _ _ d.nz]

theorem sigma_through (e : Edge W i t) (hj : j ≠ t) :
    sigma Z i j t * x = sigma W i j t - b := by
  have hi := h.old.prime.ne e
  rw [sigma,sigma,d.r hi,h.R_fixed hi hj,d.edge i]
  have hn : H W i t ≠ 0 := e
  have hu := d.nz
  field_simp; ring

end Diagonal
end Rank2.Internal.Exchange
