import WLMI.ThreadBits.Laws

/-! # Execution of control flow with indexed invariants -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight PivotBits.TraceCheck
open Twin (Value Instruction)
variable {k n m : ℕ} {a b c : Twin.Tree} {x : V}

theorem if_run (ha : OK k a x) (hb : (out a x).flag = true → OK k b x)
    (hc : (out a x).flag = false → OK k c x) : OK k (.branch a b c) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,List.mem_append] at he
  rcases he with h|h
  · exact ha e h
  split at h
  · exact hb (by assumption) e h
  · exact hc (by simpa only [Bool.not_eq_true] using ‹_ ≠ true›) e h

theorem option_run (ha : OK k a x) (hb : (out a x).maybe = none → OK k b x)
    (hc : ∀ y, (out a x).maybe = some y → OK k c (.prod x y)) : OK k (.option a b c) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,List.mem_append] at he
  rcases he with h|h
  · exact ha e h
  split at h
  · exact hb (by assumption) e h
  · exact hc _ (by assumption) e h

theorem either_run (ha : OK k a x) (hb : ∀ y, (out a x).out = .inl y → OK k b (.prod x y))
    (hc : ∀ y, (out a x).out = .inr y → OK k c (.prod x y)) : OK k (.sum a b c) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,List.mem_append] at he
  rcases he with h|h
  · exact ha e h
  split at h
  · exact hb _ (by assumption) e h
  · exact hc _ (by assumption) e h

end WLMI.ThreadBits
