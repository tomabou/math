import Rank2.Reference.Evaluate

/-! The specification uses field formulas. The actual solver executes
only the compiled scalar operations on the input buffers. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Audit Run

inductive Plan (n p m : ℕ) where
  | output : Report n p m → Plan n p m
  | branch : Fml → Plan n p m → Plan n p m → Plan n p m

variable {n p m L : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Data n p m K} {h : K → ℕ}

namespace Plan

def compile : Plan n p m → Solver n p m
  | .output r => Normal.finish _ r
  | .branch f u v => test f u.compile v.compile

def meter : Plan n p m → ℕ
  | .output _ => 1+3*m
  | .branch f u v => price f + max u.meter v.meter

def eval (a : Data n p m K) : Plan n p m → Report n p m
  | .output r => r
  | .branch f u v => if f.eval (theory (entriesOf a 0)) then u.eval a else v.eval a

theorem simple (q : Plan n p m) : Normal.Simple (2+n+p+m) q.compile := by
  induction q with
  | output r =>
    have h : r.1.val ≤ min n p := Nat.le_of_lt_succ r.1.isLt
    exact .pair (.number (by omega)) (.mask (by omega) fun _ => .flag _)
  | branch f _ _ hu hv => exact test_simple f hu hv

theorem compiled (hs : Charge a h L) (q : Plan n p m) :
    Paid h a L q.compile (decode (q.eval a)) q.meter := by
  induction q with
  | output r => exact (Normal.finish_ok r).weaken le_rfl (Nat.zero_le _)
  | branch f u v hu hv =>
    rw [eval,apply_ite decode]
    exact test_ok hs f (relax hu (le_max_left ..)) (relax hv (le_max_right ..))

end Plan
end Rank2.Reference
