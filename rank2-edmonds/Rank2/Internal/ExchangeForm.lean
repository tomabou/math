import Rank2.Internal.ExchangeOff

/-! Each active exchange is detected by the same three-by-three border
pivot used for the split checks. The statement also holds before cleaning. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

theorem ext₂ {U V : Mat2 K} (a : U 0 0 = V 0 0) (b : U 0 1 = V 0 1)
    (c : U 1 0 = V 1 0) (d : U 1 1 = V 1 1) : U = V := by
  ext p q
  fin_cases p <;> fin_cases q
  · exact a
  · exact b
  · exact c
  · exact d

namespace Diagonal
variable {a b : K}
variable (d : Diagonal W Z t x a b) (h : Match W Z t)
include d h

theorem leftLabels : Labels W t (lead W Z t b) (lead W Z t b) := by
  refine ⟨?_,fun _ _ _ _ e => e,?_⟩
  · intro i j hi hj e
    by_cases f : H W j t = 0
    · exact (d.far h hi ⟨hj,f⟩ e).1
    exact d.front h hi f e
  intro i j e f hn
  exact iff_of_true (fun g => hn (d.through h e f g)) hn

theorem rightLabels : Labels W t (follow W Z t b) (follow W Z t b) := by
  refine ⟨?_,fun _ _ _ _ e => e,?_⟩
  · intro i j hi hj e
    by_cases f : H W j t = 0
    · exact (d.far h hi ⟨hj,f⟩ e).2
    exact d.rear h hi f e
  intro i j e f hn
  exact iff_of_true (fun g => hn (by rw [h.flipped e,h.flipped f,d.through h e f g])) hn

theorem form (hi : i ≠ t) (e : Edge W j t) :
    Z i t = Cut.form (W i t) (W j t) (Z j t) ∧
    Z t i = Cut.form (Z t j) (W t j) (W t i) := by
  have hp := h.old.prime
  have hj := hp.ne e
  have h₁ := (d.leftLabels h).constant hp hi hj
  have h₂ := (d.rightLabels h).constant hp hi hj
  unfold lead at h₁
  unfold follow at h₂
  have q : Q Z i t = Q Z j t + Q W i t - Q W j t + (P W i t - P W j t)*b := by
    linear_combination h₁
  have q' : Q Z t i = Q W t i + Q Z t j - Q W t j - b*(R W t i - R W t j) := by
    linear_combination -h₂
  have e' : H W j t ≠ 0 := e
  have h₃ := d.reverse h.old.standard h.new.standard j
  constructor <;> apply ext₂ <;>
    simp only [Cut.form,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply,
      ←show ∀ u v, H Z u v = Z u v 1 0 from fun _ _ => rfl,
      ←show ∀ u v, P Z u v = Z u v 0 0 from fun _ _ => rfl,
      ←show ∀ u v, Q Z u v = Z u v 0 1 from fun _ _ => rfl,
      ←show ∀ u v, R Z u v = Z u v 1 1 from fun _ _ => rfl,
      ←show ∀ u v, H W u v = W u v 1 0 from fun _ _ => rfl,
      ←show ∀ u v, P W u v = W u v 0 0 from fun _ _ => rfl,
      ←show ∀ u v, Q W u v = W u v 0 1 from fun _ _ => rfl,
      ←show ∀ u v, R W u v = W u v 1 1 from fun _ _ => rfl,
      d.edge i,d.edge j,d.p hi,d.p hj,d.r hi,d.r hj,q,q',h₃,d.reverse h.old.standard h.new.standard i,
      d.p' hi,d.p' hj,d.r' hi,d.r' hj,h.old.standard.swap i t,h.old.standard.swap j t] <;>
    field_simp <;> ring

end Diagonal

theorem Match.form (h : Match W Z t) (hi : i ≠ t) (e : Edge W j t) :
    Z i t = Cut.form (W i t) (W j t) (Z j t) ∧
    Z t i = Cut.form (Z t j) (W t j) (W t i) := by
  obtain ⟨_,_,_,hd⟩ := h.diagonal
  exact hd.form h hi e

end Rank2.Internal.Exchange
