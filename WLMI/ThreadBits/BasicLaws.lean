import WLMI.ThreadBits.Iteration
import WLMI.ThreadBits.Decisions
import WLMI.ThreadBits.Countdown

/-! # Execution of control flow with indexed invariants -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight PivotBits.TraceCheck
open Twin (Value Instruction)
variable {k n m : ℕ} {a b c : Twin.Tree} {x : V}

theorem direct : Laws nativeMachine where
  run := by
    intro X Y I J c h u
    change out (Twin.tree c) (I.repr u) = _
    rw [out,erase_observe,h.erased]
    rfl
  numeric _ h := atom h
  alarm := Setup.safe_alarm
  branch := if_run
  option := option_run
  sum := either_run
  repeatUntil := until_run
  fold := for_run
  stream := sequence_run
  unwind := unwind_run

variable {z y : V} {g : Instruction → Twin.Tree} {U : ℕ}

theorem reorder_ok (ha : safe g U z k a (.prod x y)) :
    OK k (reorder (wrap (compile g U a))) (.prod (.prod z x) y) := by
  apply seq (free rfl)
  rw [shuffle,out_pair,out_pair,out_seq,out_seq,out_atom,out_atom,out_atom,out_atom]
  exact delay_ok ha 2

theorem feed_out (g : Instruction → Twin.Tree) (U : ℕ) (a : Twin.Tree) (z x y : V) :
    out (feed (compile g U a) U) (.prod (.prod z x) y) = value g U z a (.prod x y) := by
  simp only [feed,delay_out,reorder,shuffle,out_seq,out_pair,out_atom,wrap]
  rfl

theorem choose_safe (ha : safe g U z k a x)
    (hb : (value g U z a x).flag = true → safe g U z k b x)
    (hc : (value g U z a x).flag = false → safe g U z k c x) :
    safe g U z k (.branch a b c) x := by
  apply delay_ok
  apply if_run (delay_ok ha 2)
  · rw [delay_out]; exact fun h => delay_ok (hb h) 2
  · rw [delay_out]; exact fun h => delay_ok (hc h) 2

end WLMI.ThreadBits
