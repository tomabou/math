import WLMI.ThreadBits.BasicLaws

/-! # Execution of control flow with indexed invariants -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight PivotBits.TraceCheck
open Twin (Value Instruction)
variable {k n m : ℕ} {a b c : Twin.Tree} {x : V}

variable {z y : V} {g : Instruction → Twin.Tree} {U : ℕ}

theorem opt_safe (ha : safe g U z k a x)
    (hb : (value g U z a x).maybe = none → safe g U z k b x)
    (hc : ∀ y, (value g U z a x).maybe = some y → safe g U z k c (.prod x y)) :
    safe g U z k (.option a b c) x := by
  apply delay_ok
  apply option_run (delay_ok ha 2)
  · rw [delay_out]
    exact fun h => delay_ok (delay_ok (hb h) 2) 7
  · rw [delay_out]
    exact fun y h => reorder_ok (hc y h)

theorem sum_safe (ha : safe g U z k a x)
    (hb : ∀ y, (value g U z a x).out = .inl y → safe g U z k b (.prod x y))
    (hc : ∀ y, (value g U z a x).out = .inr y → safe g U z k c (.prod x y)) :
    safe g U z k (.sum a b c) x := by
  apply delay_ok
  apply either_run (delay_ok ha 2)
  · rw [delay_out]; exact fun y h => reorder_ok (hb y h)
  · rw [delay_out]; exact fun y h => reorder_ok (hc y h)

theorem loop_safe (I : ℕ → V → Prop) (ha : safe g U z k a x) (hi : I n (value g U z a x))
    (hb : ∀ i, i < n → ∀ y, I (i+1) y → safe g U z k b (.prod x y) ∧
      ∀ v, (value g U z b (.prod x y)).out = .inl v → I i v) :
    safe g U z k (.repeatUntil n a b) x := by
  apply delay_ok
  apply until_run I (delay_ok ha 2)
  · rw [delay_out]; exact hi
  intro i h y hy
  rw [feed_out]
  exact ⟨feed_ok (hb i h y hy).1,(hb i h y hy).2⟩

theorem indexed_safe (I : ℕ → V → Prop) (ha : safe g U z k a x) (hi : I n (value g U z a x))
    (hb : ∀ i, i < n → ∀ y, I (i+1) y → safe g U z k b (.prod x (.prod (.nat i) y)) ∧
      I i (value g U z b (.prod x (.prod (.nat i) y)))) :
    safe g U z k (.fold n a b) x := by
  apply delay_ok
  apply for_run I (delay_ok ha 2)
  · rw [delay_out]; exact hi
  intro i h y hy
  rw [feed_out]
  exact ⟨feed_ok (hb i h y hy).1,(hb i h y hy).2⟩

theorem emit_safe (I : ℕ → V → Prop) (ha : safe g U z k a x) (hi : I n (value g U z a x))
    (hb : ∀ i, i < n → ∀ y, I (i+1) y → safe g U z k b (.prod x y) ∧
      I i (value g U z b (.prod x y)).snd) :
    safe g U z k (.stream n a b) x := by
  apply delay_ok
  apply sequence_run I (delay_ok ha 2)
  · rw [delay_out]; exact hi
  intro i h y hy
  rw [feed_out]
  exact ⟨feed_ok (hb i h y hy).1,(hb i h y hy).2⟩

theorem stack_safe (I : List V → V → Prop) (ha : safe g U z k a x) (hb : safe g U z k b x)
    (hi : I (value g U z a x).items (value g U z b x))
    (hc : ∀ u us y, I (u::us) y → safe g U z k c (.prod x (.prod u (.prod (.stack us) y))) ∧
      I us (value g U z c (.prod x (.prod u (.prod (.stack us) y))))) :
    safe g U z k (.unwind a b c) x := by
  apply delay_ok
  apply unwind_run I (delay_ok ha 2) (delay_ok hb 2)
  · rw [delay_out,delay_out]; exact hi
  intro u us y hy
  rw [feed_out]
  exact ⟨feed_ok (hc u us y hy).1,(hc u us y hy).2⟩

end WLMI.ThreadBits
