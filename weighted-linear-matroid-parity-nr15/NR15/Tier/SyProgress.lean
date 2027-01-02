import NR15.Tier.SyGrow
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}

/-- The only repeated falling interval follows the release of the one
unary frame. The only repeated rising interval starts by a shear. -/
def rank (s : State F) (g : Mode F) :=
  if g.1 = 0 then 0 else if g.1 = 1 then
    (if (coil s).1 = 0 then 2 else 1)
  else if g.1 = 2 then (if g.2 = 0 then 3 else 4)
  else 5

theorem rank_le : rank s g ≤ 5 := by unfold rank;split_ifs <;> omega
theorem rank_two (s : State F) (z : 2 ≤ g.1) : 2 < rank s g := by
  unfold rank;split_ifs <;> omega

theorem progress (a : Solid A s) (w : Pick A s g) (u : Legal A s g d)
    (m : Event A s g d) (v : Pick A (step s g d) h) :
    rank s g < rank (step s g d) h := by
  cases w with
  | sleep l r =>
    have p : 1 ≤ h.1 := by
      apply v.ge_one
      rcases m with b|b|b
      · exact (Nat.zero_ne_one b.1.1).elim
      · exact .inl (touch_one b)
      exact .inr (touch_two b)
    unfold rank; split_ifs <;> norm_num at * <;> omega
  | fall l r =>
    rcases m with b|b|b
    · have z := v.ge_one (raised a b r)
      have m : (coil (step s (1,0) d)).1 = 0 := by
        rw [step_coil,carry,b.2];simp
      have y := b.1.2
      simp only [rank,m,one_ne_zero,↓reduceIte,y.ne']
      split_ifs <;> omega
    · have y := rank_two (step s (1,0) d) (v.ge_two (touch_one b))
      refine lt_of_le_of_lt ?_ y
      simp [rank];split <;> omega
    exact (Nat.lt_irrefl 0 b.1).elim
  | grow x p q =>
    have right₁ : Hit A (time (step s (2,x) d)) (right (step s (2,x) d)) := by
      rcases m with b|b|b
      · exact (by have : 2 = 1 := b.1.1;omega)
      · exact (Nat.lt_irrefl 0 b.1).elim
      exact touch_two b
    rcases clocked v (same.mpr p) right₁ with t|⟨y,n,j⟩
    · simp [rank,show h.1 ≠ 0 by omega,show h.1 ≠ 1 by omega,show h.1 ≠ 2 by omega]
      split <;> decide
    have x₀ : x = 0 := by
      by_contra b
      have e := q.same p b
      rw [step_left,step_right,total,total,show first ((2,x):Mode F) = 0 from rfl,
        show last ((2,x):Mode F) = 2 from rfl,back_price] at j
      dsimp only at j
      have := u.pos
      omega
    simp [rank,y,n,x₀]
  | enter z => exact ((Nat.lt_irrefl 3) u.small).elim

end NR15.Solo
