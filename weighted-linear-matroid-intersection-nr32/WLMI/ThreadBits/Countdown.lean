import WLMI.ThreadBits.Laws

/-! # Execution of control flow with indexed invariants -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight PivotBits.TraceCheck
open Twin (Value Instruction)
variable {k n m : ℕ} {a b c : Twin.Tree} {x : V}

theorem for_run (I : ℕ → V → Prop) (ha : OK k a x) (hi : I n (out a x))
    (hb : ∀ i, i < n → ∀ y, I (i+1) y → OK k b (.prod x (.prod (.nat i) y)) ∧
      I i (out b (.prod x (.prod (.nat i) y)))) : OK k (.fold n a b) x := by
  let f := fun (i : Fin n) y => observe b (.prod x (.prod (.nat i.val) y))
  have loop (m : ℕ) (hm : m ≤ n) (y : V) (hy : I m y) :
      ∀ e ∈ (Journal.countdown f m hm y).events, charge e.1 e.2 ≤ 2^k := by
    induction m generalizing y with
    | zero => intro _ h; cases h
    | succ m ih =>
      intro e he
      rw [Journal.countdown,ev_delay,events_bind,List.mem_append] at he
      exact he.elim ((hb m hm y hy).1 e) (ih _ _ (hb m hm y hy).2 e)
  intro e he
  unfold ev at he
  rw [observe,ev_delay,Journal.fold,events_bind,List.mem_append] at he
  exact he.elim (ha e) (loop n le_rfl _ hi e)

theorem sequence_run (I : ℕ → V → Prop) (ha : OK k a x) (hi : I n (out a x))
    (hb : ∀ i, i < n → ∀ y, I (i+1) y → OK k b (.prod x y) ∧ I i (out b (.prod x y)).snd) :
    OK k (.stream n a b) x := by
  let f := fun y => (observe b (.prod x y)).bind fun v => Journal.done (v.fst,v.snd)
  have loop (m : ℕ) (hm : m ≤ n) (y : V) (hy : I m y) :
      ∀ e ∈ (Journal.stream f m y).events, charge e.1 e.2 ≤ 2^k := by
    induction m generalizing y with
    | zero => intro _ h; cases h
    | succ m ih =>
      intro e he
      rw [Journal.stream,ev_delay,events_bind,events_bind,Journal.events,List.append_nil,
        List.mem_append] at he
      rcases he with he|he
      · exact (hb m hm y hy).1 e he
      · unfold f at he
        rw [events_bind,Journal.events,List.append_nil,result_bind] at he
        exact ih (by omega) _ (hb m hm y hy).2 e he
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,events_bind,Journal.events,List.append_nil,List.mem_append] at he
  exact he.elim (ha e) (loop n le_rfl _ hi e)

end WLMI.ThreadBits
