import Rank2.Internal.ExchangeClasses

/-! The derivative relation, as a certificate for localization of the
upper-left and lower-right entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

def X (W Z : Cells m K) (t : Fin m) (x : K) (i) := P Z i t - x * P W i t
def Y (W Z : Cells m K) (t : Fin m) (i) := R Z i t - R W i t
def twist (W Z : Cells m K) (t : Fin m) (i) := Y W Z t i / H W i t

theorem Scale.p (hs : Scale W Z t x) (i) : P Z t i = P W t i + Y W Z t i := by
  have hh := hs.into i
  unfold gap at hh
  unfold Y
  linear_combination -hh

theorem Scale.r (hs : Scale W Z t x) (i) : R Z t i = x * R W t i + X W Z t x i := by
  have hh := hs.out i
  unfold gap at hh
  unfold X
  linear_combination hh

theorem twist_eq (e : Edge W i t) : Y W Z t i = twist W Z t i * H W i t :=
  (div_mul_cancel₀ _ e).symm

namespace Match
variable (h : Match W Z t) (hs : Scale W Z t x)
include h hs

theorem equation (hi : i ≠ t) (f : Edge W j t) :
    H W i j * (X W Z t x i - X W Z t x j) =
      x * (H W i t * Y W Z t j - H W j t * Y W Z t i) := by
  have hj := h.old.prime.ne f
  have h₁ := h.slope hs f i
  rw [slope_eq,slope_eq,h.H_fixed hi hj,h.H_fixed hj hi,
    h.old.standard.swap i j,h.old.standard.swap j t,h.new.standard.swap j t,
    hs.edge i,hs.edge j,hs.p j] at h₁
  have ra : R Z i j = R W i j := by rw [R,h.fixed hi hj]; rfl
  have rb : R Z j i = R W j i := by rw [R,h.fixed hj hi]; rfl
  rw [ra,rb] at h₁
  unfold X Y at *
  linear_combination -h₁

theorem inner (e : Edge W i t) (f : Edge W j t) :
    H W i j * (X W Z t x i - X W Z t x j) =
      (x * H W i t * H W j t) * (twist W Z t j - twist W Z t i) := by
  rw [h.equation hs (h.old.prime.ne e) f,twist_eq e,twist_eq f]
  ring

theorem outside (hi : Far W i t) (hj : Far W j t) (e : Edge W i j) :
    X W Z t x i = X W Z t x j := by
  have a := h.old.standard.noEdge hi.2
  have b := h.old.standard.noEdge hj.2
  rw [X,X,(h.old.components a b e).1,(h.rigid.components (h.no a) (h.no b) (h.edge e)).1]

theorem pinned_Y (hi : Far W i t) (f : Edge W j t) (hn : H W i j = 0) : Y W Z t i = 0 := by
  have he := h.equation hs hi.1 f
  rw [hi.2,hn,zero_mul,zero_mul,zero_sub,mul_neg,←mul_assoc] at he
  exact (mul_eq_zero.mp (neg_eq_zero.mp he.symm)).resolve_left (mul_ne_zero hs.nz f)

theorem mixed (hi : Far W i t) (f : Edge W j t) (e : Edge W i j) :
    Y W Z t i = 0 ↔ X W Z t x i = X W Z t x j := by
  have he := h.equation hs hi.1 f
  rw [hi.2,zero_mul,zero_sub,mul_neg,←mul_assoc] at he
  constructor
  · intro hu
    rw [hu,mul_zero,neg_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left e)
  intro hu
  rw [hu,sub_self,mul_zero] at he
  exact (mul_eq_zero.mp (neg_eq_zero.mp he.symm)).resolve_left (mul_ne_zero hs.nz f)

theorem far_Y (hi : Far W i t) : Y W Z t i = 0 :=
  spread h.old.prime (X W Z t x) (fun i => Y W Z t i = 0)
    (fun _ _ => h.outside hs) (fun _ _ => h.pinned_Y hs) (fun _ _ => h.mixed hs) hi

theorem labels : Labels W t (X W Z t x) (twist W Z t) := by
  constructor
  · intro i j hi hj e
    by_cases f : H W j t = 0
    · exact h.outside hs hi ⟨hj,f⟩ e
    exact (h.mixed hs hi f e).mp (h.far_Y hs hi)
  · intro i j e f he
    have hh := h.inner hs e f
    rw [he,sub_self,mul_zero] at hh
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left
      (mul_ne_zero (mul_ne_zero hs.nz e) f))).symm
  intro i j e f he
  have hh := h.inner hs e f
  have h₁ := mul_ne_zero (mul_ne_zero hs.nz e) f
  have h₂ := sub_ne_zero.mpr he
  constructor
  · intro g eq
    rw [eq,sub_self,mul_zero] at hh
    exact mul_ne_zero g h₂ hh
  intro g eq
  rw [eq,zero_mul] at hh
  exact g (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left h₁)).symm

end Match
end Rank2.Internal.Exchange
