import NR15.Tier.SyDrift
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}

theorem Pick.ge_one (a : Pick A s g) (w : Hit A (time s) (left s) ∨ Hit A (time s) (right s)) :
    1 ≤ g.1 := by
  cases a with
  | sleep p q => exact (w.elim p q).elim
  | _ => simp

theorem Pick.ge_two (a : Pick A s g) (w : Hit A (time s) (left s)) :
    2 ≤ g.1 := by
  cases a <;> first | contradiction | simp

theorem rolled_price : (rolled s g).1 = (right s).1 := rfl
theorem back_price : (rolledBack s g d).1 = (right s).1 := by
  unfold rolledBack;split <;> rfl

theorem touch_one (h : Touch A (left s) (time s) (first g) d) :
    Hit A (time (step s g d)) (left (step s g d)) := h.2

theorem touch_two (h : Touch A (rolled s g) (time s) (last g) d) :
    Hit A (time (step s g d)) (right (step s g d)) := by
  have w : ¬opens s g d := fun m => by
    have y := h.1
    rw [last,m.1.1] at y;norm_num at y
  rw [step_time,step_right,rolledBack,ite_eq_right w]
  exact h.2

theorem raised (a : Solid A s) (h : opens s (1,0) d)
    (w : Hit A (time s) (right s)) :
    Hit A (time (step s (1,0) d)) (left (step s (1,0) d)) ∨
    Hit A (time (step s (1,0) d)) (right (step s (1,0) d)) := by
  obtain ⟨i,e,q,z⟩ := w.witness
  have v := a.high h.1.2
  rw [step_time,step_right,step_left,rolledBack,ite_eq_left h,rolled,
    show ((1,0):Mode F).2 = 0 from rfl,shear_zero]
  by_cases b : probe (A.2 i).2 (left s).2 = 0
  · right
    refine ⟨i,e,value_ne.mpr ⟨?_,?_⟩⟩
    · rw [total_slack,show last ((1,0):Mode F) = 0 from rfl,zero_mul,Int.ofNat_zero,sub_zero]
      exact q
    change probe _ (tweak _ _ _) ≠ 0
    rw [probe_tweak,b,mul_zero,sub_zero]
    exact z
  left
  refine ⟨i,e,value_ne.mpr ⟨?_,b⟩⟩
  rw [total_slack,show first ((1,0):Mode F) = 2 from rfl]
  unfold slack at q ⊢
  have := h.2
  omega

theorem clocked (u : Pick A s g) (d : Hit A (time s) (left s))
    (w : Hit A (time s) (right s)) :
    3 ≤ g.1 ∨ g.1 = 2 ∧ g.2 ≠ 0 ∧ (left s).1 = (right s).1 := by
  cases u with
  | grow x h q =>
    have z : x ≠ 0 := fun e => by
      rw [e,neg_zero,weak_snd] at q
      exact q w
    exact .inr ⟨rfl,z,q.same d z⟩
  | enter => exact .inl le_rfl
  | _ => contradiction

end NR15.Solo
