import Rank2.Internal.ExchangeForm

/-! Transfer a three-by-three pivot identity back through column feedback. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

open Cut (src)
open Rank2.Prime (feedback)

theorem strip (M N D : Mat2 K) (f g : Cut.Row K) :
    Cut.form (M-src*f) (N-src*f) (D-src*g) = Cut.form M N D-src*g := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Cut.form,src,Matrix.mul_apply] <;> ring

structure Raw (W Z : Cells m K) (t : Fin m) : Prop where
  old : Rigid (clean W)
  new : Silent (clean Z) (Support.all m)
  same : Edge Z = Edge W
  fixed : ∀ ⦃i j⦄, i ≠ t → j ≠ t → Z i j = W i j

theorem clean_edge (W : Cells m K) : Edge (clean W) = Edge W := by
  ext i j; simp [Edge,H]

namespace Raw
variable (h : Raw W Z t)
include h

theorem feedback_eq (hi : i ≠ t) : feedback Z i = feedback W i := by
  simp [feedback,delta,h.fixed hi hi]

theorem match_ : Match (clean W) (clean Z) t := by
  refine ⟨h.old,h.new,by rw [clean_edge,clean_edge,h.same],?_⟩
  intro i j hi hj
  rw [clean,clean,h.fixed hi hj,h.feedback_eq hj]

theorem form (hi : i ≠ t) (e : Edge W j t) :
    Z i t = Cut.form (W i t) (W j t) (Z j t) ∧
    Z t i = Cut.form (Z t j) (W t j) (W t i) := by
  have e' : Edge (clean W) j t := by rw [clean_edge]; exact e
  have hj := h.old.prime.ne e'
  obtain ⟨a,b⟩ := h.match_.form hi e'
  simp only [clean,h.feedback_eq hi,h.feedback_eq hj,strip] at a b
  exact ⟨sub_left_injective a,
    sub_left_injective b⟩

end Raw
end Rank2.Internal.Exchange
