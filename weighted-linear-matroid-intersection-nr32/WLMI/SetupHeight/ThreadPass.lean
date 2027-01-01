import WLMI.SetupHeight.ThreadChecks
import WLMI.SetupHeight.Prefix

/-! # Transfer the interrupted candidate to the actual pass instruction -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.BodyHeight WLMI.PivotBits.TraceCheck WLMI.Model
open Twin (tree Link Instruction)
variable {K X Y : Type} [Field K] [DecidableEq K] {k t u : ℕ} {a : Twin.Tree} {x : V}

theorem remove_delay (h : OK k (delay a t) x) : OK k a x := by
  induction t with
  | zero => exact h
  | succ n ih =>
    apply ih
    intro e he
    apply h e
    rw [delay,ev_seq]
    exact List.mem_append_right _ he

theorem shorter (ht : t ≤ u) (h : OK k (.alarm u a) x) : OK k (.alarm t a) x := by
  intro e he
  apply h e
  rw [Setup.alarm_events] at he ⊢
  rcases Setup.watched_bind (Journal.done ()) (fun _ => observe a x) ht e he with h'|h'
  · cases h'
  · exact h'

theorem interrupted {R : Runtime K} (H : Checks R) (p : LV.Jet K X Y) (x : V)
    (h : ∀ ξ : (Twin.draw p.tape).Space,
      H.machine.safe k (.alarm u (tree p.body)) (.prod x ((Twin.draw p.tape).load ξ))) :
    Setup.Limited (H.fee k) u (Twin.pass R.s R.U p) (.prod x R.load) := by
  intro ξ
  apply Setup.alarm_seq
  · exact free rfl
  have hv := h ξ
  change OK (H.fee k) (compile R.gates R.U (.alarm u (tree p.body)))
    (.prod R.load (.prod x _)) at hv
  rw [compile] at hv
  have hh := shorter (Nat.le_mul_of_pos_left u (pace_pos R.U)) (remove_delay hv)
  change OK _ (.alarm _ (tree (Cmd.thread R.s R.U p.body).wrap))
    (.prod R.load (.prod x ((Twin.draw p.tape).load ξ)))
  rw [Cmd.wrap,tree_delay,tree_thread R.realizes]
  exact hh

end WLMI.ThreadBits
end
