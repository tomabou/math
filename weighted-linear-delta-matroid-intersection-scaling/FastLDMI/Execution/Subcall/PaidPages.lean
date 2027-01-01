import FastLDMI.Execution.Subcall.Live

/-! # All iterations of the margin calculation consume positive steps -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Pages

structure Funded (w : Pages A B C) : Prop where
  first : Positive w.start
  next : Positive w.expand
  last : Positive w.finish

variable {w : Pages A B C} (h : Funded w) {R D s p : ℕ} {a : A × ℕ}
  {v y : B} {x : C} {l : Tape}

include h

theorem Funded.live_open : Live (w.openTape a) :=
  ((((live_units _).append (live_number _)).append (live_units _)).append
    (live_eval (h.first _))).append (live_units _)

theorem Funded.live_check : Live (w.checkTape R D s p y) :=
  ((((((live_units _).append (live_number _)).append (live_units _)).append
    (live_eval (h.next _))).append (live_units _)).append (live_number _)).append (live_units _)

theorem Funded.live_commit : Live (w.commitTape s p v) :=
  ((live_units _).append (live_eval (h.last _))).append (live_units _)

theorem Funded.pass (d : Pass w R D y s p x l) : Live l := by
  induction d with
  | done => exact h.live_check.append h.live_commit
  | more _ _ _ ih => exact (h.live_check.append (live_units _)).append ih

theorem Funded.paid (R D : ℕ) : Paid (w.run R D) := by
  rintro a x l ⟨t,d,e⟩
  rw [e]
  exact h.live_open.append (h.pass d)

omit h

open Tier.Panel Tier.Tail
theorem fixed_funded [DecidableEq T] [DecidableEq I] [Field K] [DecidableEq K]
    (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ) :
    Funded (fixed cfg π α) := by
  constructor <;> intro z <;> exact ServiceTime.bind_pos _ _

end Pages

end
end FastLDMI.Subcalls
