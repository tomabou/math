import NR15.Tier.SyChain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}

theorem rolled_later (h : ¬Event A s g d) :
    rolled (step s g d) (after g) = total (rolled s g) (last g) d := by
  rw [rolled,show (after g).2 = 0 from rfl,shear_zero,step_right,skip h]

theorem Safe.sum (u : Safe A (total r k d) (t+d) k e) :
    Safe A r t k (d+e) := by
  intro i b y
  have w := u i b y
  rw [total_slack] at w
  rw [Nat.mul_add]
  omega

theorem Legal.append (q : Legal A s g d) (h : ¬Event A s g d)
    (l : Legal A (step s g d) (after g) e) : Legal A s g (d+e) := by
  refine ⟨Nat.add_pos_left q.pos _,q.small,?_,l.one.sum,?_⟩
  · intro m
    have y := (carry_same q h m.1).resolve_right (fun v => (Nat.ne_of_gt m.2) v.2)
    have a := (q.valid m).lt_of_ne (fun b => h (.inl ⟨m,b⟩))
    have u := l.valid ⟨m.1,by rw [step_coil,y]; exact Nat.sub_pos_of_lt a⟩
    rw [step_coil,y] at u
    dsimp only at u
    omega
  have w := l.two
  rw [rolled_later h] at w
  exact w.sum

theorem event_later (q : Legal A s g d) (h : ¬Event A s g d) :
    Event A (step s g d) (after g) e ↔ Event A s g (d+e) := by
  rw [Event,Event,later_open q h,step_left,rolled_later h,step_time,
    show first (after g) = first g from rfl,show last (after g) = last g from rfl,
    touch_total,touch_total]

theorem Pick.later (a : Pick A s g) (l : g.1 < 3) (h : ¬Event A s g d) :
    Pick A (step s g d) (after g) := by
  have x (l : 0 < first g) : ¬Hit A (time (step s g d)) (left (step s g d)) :=
    fun y => h (.inr (.inl ⟨l,y⟩))
  have y (l : 0 < last g) : ¬Hit A (time (step s g d)) (right (step s g d)) := by
    rw [step_time,step_right,skip h]
    exact fun y => h (.inr (.inr ⟨l,y⟩))
  cases a with
  | sleep a b => exact .sleep (x Nat.one_pos) (y Nat.one_pos)
  | fall a b =>
    refine .fall (x (Nat.succ_pos 1)) ?_
    rw [step_time,step_right,skip h,rolled,show ((1, 0):Mode F).2 = 0 from rfl,shear_zero]
    exact same.mpr b
  | grow m w v =>
    refine .grow 0 (same.mpr w) ?_
    rw [neg_zero,weak_snd]
    exact y (Nat.succ_pos 1)
  | enter z => exact ((Nat.lt_irrefl 3) l).elim

end NR15.Solo
