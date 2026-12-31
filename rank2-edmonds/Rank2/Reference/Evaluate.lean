import Rank2.Reference.Condition

/-! Continuations are costed one at a time. A continuation passed
through two alternatives is executed at most once. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Run

variable {n p m L w : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Data n p m K} {h : K → ℕ}

private theorem yesAnd {α : Type} (c d : Bool) (x y : α) :
    (if c && d then x else y) = if c then (if d then x else y) else y := by
  cases c <;> rfl

private theorem yesOr {α : Type} (c d : Bool) (x y : α) :
    (if c || d then x else y) = if c then x else (if d then x else y) := by
  cases c <;> rfl

private theorem yesNot {α : Type} (c : Bool) (x y : α) :
    (if !c then x else y) = if c then y else x := by
  cases c <;> rfl

theorem test_ok (hs : Charge a h L) (f : Fml) {u v : Solver n p m}
    {r t : ℕ × Support m} (hu : Paid h a L u r w) (hv : Paid h a L v t w) :
    Paid h a L (test f u v) (if f.eval (theory (entriesOf a 0)) then r else t)
      (price f + w) := by
  induction f generalizing u v r t w with
  | eq e d =>
    let c := theory (entriesOf a 0) e d
    have hc : Meets ((if c then u else v).run h a) (if c then r else t) w (L*w+2) := by
      cases c
      · exact hv
      · exact hu
    apply (Code.cond_meets (equate hs e d) hc).weaken
    · rw [price];omega
    · exact max_le (mono _ (by rw [price];omega)) (mono _ (Nat.le_add_left ..))
  | yes => simpa only [test,Fml.eval,price,↓reduceIte,Nat.zero_add] using hu
  | no => simpa only [test,Fml.eval,price,Bool.false_eq_true,↓reduceIte,Nat.zero_add] using hv
  | and f g hf hg =>
    have hh := hf (hg hu hv) (relax hv (Nat.le_add_left ..))
    rw [test,price,Nat.add_assoc]
    rw [← yesAnd] at hh; exact hh
  | or f g hf hg =>
    have hh := hf (relax hu (Nat.le_add_left ..)) (hg hu hv)
    rw [test,price,Nat.add_assoc]
    rw [← yesOr] at hh; exact hh
  | not f hf =>
    have hh := hf hv hu
    rw [test,price]
    rw [← yesNot] at hh; exact hh

end Rank2.Reference
