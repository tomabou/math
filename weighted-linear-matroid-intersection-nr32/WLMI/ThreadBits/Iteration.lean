import WLMI.ThreadBits.Laws

/-! # Execution of control flow with indexed invariants -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight PivotBits.TraceCheck
open Twin (Value Instruction)
variable {k n m : ℕ} {a b c : Twin.Tree} {x : V}

theorem until_run (I : ℕ → V → Prop) (ha : OK k a x) (hi : I n (out a x))
    (hb : ∀ i, i < n → ∀ y, I (i+1) y → OK k b (.prod x y) ∧
      ∀ z, (out b (.prod x y)).out = .inl z → I i z) : OK k (.repeatUntil n a b) x := by
  let f := fun y => (observe b (.prod x y)).bind fun p => Journal.done p.out
  have loop (m : ℕ) (hm : m ≤ n) (y : V) (hy : I m y) :
      ∀ e ∈ (Journal.repeatLog f m y).events, charge e.1 e.2 ≤ 2^k := by
    induction m generalizing y with
    | zero => intro _ h; cases h
    | succ m ih =>
      intro e he
      rw [Journal.repeatLog,ev_delay,events_bind,List.mem_append] at he
      rcases he with he|he
      · unfold f at he
        rw [events_bind,Journal.events,List.append_nil] at he
        exact (hb m hm y hy).1 e he
      split at he
      · rename_i z hz
        unfold f at hz
        rw [result_bind] at hz
        exact ih (by omega) _ ((hb m hm y hy).2 z hz) e he
      · cases he
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,events_bind,Journal.events,List.append_nil,List.mem_append] at he
  exact he.elim (ha e) (loop n le_rfl _ hi e)

theorem unwind_run (I : List V → V → Prop) (ha : OK k a x) (hb : OK k b x)
    (hi : I (out a x).items (out b x))
    (hc : ∀ u us y, I (u::us) y → OK k c (.prod x (.prod u (.prod (.stack us) y))) ∧
      I us (out c (.prod x (.prod u (.prod (.stack us) y))))) : OK k (.unwind a b c) x := by
  let f := fun u us y => observe c (.prod x (.prod u (.prod (.stack us) y)))
  have loop (us : List V) (y : V) (hy : I us y) :
      ∀ e ∈ (Journal.unwind f us y).events, charge e.1 e.2 ≤ 2^k := by
    induction us generalizing y with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro e he
      rw [Journal.unwind,ev_delay,events_bind,List.mem_append] at he
      exact he.elim ((hc _ _ _ hy).1 e) (ih _ (hc _ _ _ hy).2 e)
  intro e he
  unfold ev at he
  rw [observe,events_bind,events_bind,ev_delay,List.mem_append,List.mem_append] at he
  exact he.elim (ha e) (fun h => h.elim (hb e) (loop _ _ hi e))

end WLMI.ThreadBits
