import Rank2.OnlineExtension.Root

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

variable [Fact p.Prime] [CharP K p]

theorem of_digits (h : Valid p B) (i : ℕ) : eval p B (digits p B i) = 0 := by
  induction B generalizing i with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b,t⟩ := a
    rw [Valid] at h
    obtain ⟨hl,rfl,ht⟩ := h
    rw [digits,add,scale,here ht,grow _ (ih hl _) _,mul_zero,add_zero]

theorem place (h : Valid p ((x,y)::B)) (i : ℕ) :
    eval p B (digits p ((x,y)::B) i) = ((i%p:ℕ):K)*y := by
  rw [Valid] at h
  rw [digits,add,scale,of_digits h.1,h.2.1,add_zero]

theorem unique (h : Valid p B) (hi : i < size p B) (hj : j < size p B)
    (he : digits p B i = digits p B j) : i = j := by
  have hp := (Fact.out : p.Prime).pos
  induction B generalizing i j with
  | nil => simp [size] at hi hj;omega
  | cons a l ih =>
    obtain ⟨b,t⟩ := a
    have hx := congrArg (eval p l) he
    rw [place h,place h] at hx
    rw [Valid] at h
    have ht : i%p = j%p := CharP.natCast_injOn_Iio K p (Nat.mod_lt _ hp)
      (Nat.mod_lt _ hp) (mul_right_cancel₀ h.2.2 hx)
    rw [digits,digits,ht] at he
    rw [size_cons,Nat.mul_comm p] at hi hj
    have hu := ih h.1 ((Nat.div_lt_iff_lt_mul hp).mpr hi)
      ((Nat.div_lt_iff_lt_mul hp).mpr hj) (add_left_cancel he)
    exact (Nat.mod_add_div i p).symm.trans (by rw [ht,hu,Nat.mod_add_div])

theorem to_digits (h : Valid p B) (hx : eval p B x = 0) :
    ∃ i : ℕ, i < size p B ∧ digits p B i = x := by
  have hp := (Fact.out : p.Prime).pos
  induction B generalizing x with
  | nil => exact ⟨0,by simp [size],Eq.symm hx⟩
  | cons a l ih =>
    obtain ⟨b,t⟩ := a
    rw [Valid] at h
    rw [eval] at hx
    obtain ⟨u,hu,hq⟩ := roots.mp (sub_eq_zero.mp hx)
    have ht : (u:K)*t = eval p l x := (eq_div_iff h.2.2).mp hq
    have hz : eval p l (x-u*b) = 0 := by
      rw [sub,scale,←h.2.1,ht,sub_self]
    obtain ⟨v,hv,hr⟩ := ih h.1 hz
    refine ⟨u+p*v,?_,?_⟩
    · rw [size_cons]
      have hh := Nat.mul_le_mul_left p (show v+1 ≤ size p l from hv)
      rw [Nat.mul_succ] at hh
      omega
    rw [digits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,
      Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hu,zero_add,hr,add_sub_cancel]

end Rank2.OnlineExtension.Span
