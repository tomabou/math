import NR53.RatioSelected
import NR53.RatioChoice
import NR53.Dense

/-! In a square subroutine the selected budget pays for the original multiplication and inverse. The surrounding wide transformations use the dimension test. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Elim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {s : ℝ} {a : I → X} {n t : I → ℕ} {A B : I → Grid F}

def WideChoice.invoice (s : ℝ) (n t : I → ℕ) := fun i => WideChoice.tariff s (n i) (t i)

namespace Dense
variable (h : Dense F s n t)
include h

theorem limit : Budget (WideChoice.invoice s n t) := WideChoice.enough_time h.pos h.box h.gt.le

theorem panel (i : I) : (n i:ℝ) ≤ WideChoice.invoice s n t i ∧ (t i:ℝ) ≤ WideChoice.invoice s n t i ∧
    (n i:ℝ)*t i ≤ WideChoice.invoice s n t i :=
  WideChoice.box (h.pos i) ((h.pos i).trans_le (h.box i)) h.gt.le le_rfl le_rfl

theorem corner (i : I) : (n i:ℝ) ≤ WideChoice.invoice s n t i ∧ (n i:ℝ) ≤ WideChoice.invoice s n t i ∧
    (n i:ℝ)*n i ≤ WideChoice.invoice s n t i :=
  WideChoice.box (h.pos i) ((h.pos i).trans_le (h.box i)) h.gt.le le_rfl (h.box i)

theorem diagonal (size : Paid F a n (WideChoice.invoice s n t))
    (left : Paid F a A (WideChoice.invoice s n t)) (right : Paid F a B (WideChoice.invoice s n t)) :
    Paid F a (fun i => mm (n i) (A i) (B i)) (WideChoice.invoice s n t) := by
  let x := fun i => ((n i,n i),A i,B i)
  exact (((size.pair size).pair (left.pair right)).pair size).seq
    ((h.prod.wide h.gt.le x n h.pos (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)).mono
        (fun i => WideChoice.regular (h.pos i) (h.box i) h.gt.le))

theorem inverse (size : Paid F a n (WideChoice.invoice s n t))
    (mat : Paid F a A (WideChoice.invoice s n t)) :
    Paid F a (fun i => Elim.invert (n i) (A i)) (WideChoice.invoice s n t) :=
  (size.pair mat).seq ((paid_invert h.prod h.gt n A h.pos).mono
    (fun i => WideChoice.power (h.pos i) (h.box i) h.gt.le))

end Dense

end NR53
