import NR15.Tier.SyNext
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F] {f : Forecast F} {o w : State F}

def noon (f : Forecast F) := time (f 5).1
def joins (f : Forecast F) := (f 5).2.1.1 = 3

theorem route_next (A : ArrayIn F) (o : State F) (n i : ℕ) :
    route A o n (i+1) = feed A n (route A o n i) := rfl

theorem stamps (A : ArrayIn F) (o : State F) (n : ℕ) :
    Monotone (fun i => time (route A o n i).1) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [route_next,feed]
  split
  · exact Nat.le_add_right .. 
  exact le_rfl

theorem frozen (u : ¬waiting (route A o n i)) (a : i ≤ j) :
    route A o n j = route A o n i := by
  induction j, a using Nat.le_induction with
  | base => rfl
  | succ j m ih =>
    rw [route_next,ih,feed];exact ite_eq_right u

theorem route_go (h : waiting (route A o n i)) :
    time (route A o n (i+1)).1 = leave (route A o n i) := by
  rw [route_next,feed]
  unfold waiting at h
  rw [ite_eq_left h];rfl

theorem Visit.deadline (u : Visit A o n w) :
    time w ≤ noon (route A o n) := by
  obtain ⟨k,s,g,d,q⟩ := u
  have p := q.path.bound
  rcases q.rest with ⟨rfl,rfl⟩|⟨l,m,rfl⟩
  · have h := stamps A o n p
    dsimp only at h
    rw [q.base] at h
    exact h
  have x : k < 5 := q.rank₀.trans_lt (by
    unfold rank
    have := l.small
    split_ifs <;> omega)
  have y := (q.path.here.2 (by rw [q.base,step_time];exact Nat.lt_add_of_pos_right l.pos))
  have a := stamps A o n x
  change time (route A o n (k+1)).1 ≤ _ at a
  rw [route_go y.1] at a
  exact y.2.le.trans a

theorem Visit.join (u : Visit A o n w) :
    (joins (route A o n) ∧ noon (route A o n) ≤ time w) ↔ (mode A w).1 = 3 := by
  obtain ⟨k,s,g,d,q⟩ := u
  constructor
  · rintro ⟨m,b⟩
    have x : route A o n 5 = route A o n k := by
      rcases q.path.bound.eq_or_lt with rfl|l
      · rfl
      by_cases r : waiting (route A o n k)
      · have y := stamps A o n l
        change time (route A o n (k+1)).1 ≤ _ at y
        rw [route_go r] at y
        have z := q.path.here.1
        have e := (Nat.lt_add_of_pos_right r.2).trans_le (y.trans b)
        exact ((q.path.here.2 e).2.not_ge (y.trans b)).elim
      exact frozen r q.path.bound
    rw [joins,x,q.base] at m
    rcases q.rest with ⟨rfl,rfl⟩|⟨l,r,rfl⟩
    · rw [← q.choice.unique (choose _ _)]
      exact m
    exact (l.small.ne m).elim
  intro a
  rcases q.rest with ⟨rfl,rfl⟩|⟨l,m,rfl⟩
  · rw [← q.choice.unique (choose _ _)] at a
    have d : ¬waiting (route A o n k) := by rw [q.base];simp [waiting,a]
    rw [joins,noon,frozen d q.path.bound,q.base]
    exact ⟨a,le_rfl⟩
  rw [← (q.choice.later l.small m).unique (choose _ _)] at a
  exact (l.small.ne a).elim

theorem Visit.joined (u : Visit A o n w) (a : (mode A w).1 = 3) :
    (route A o n 5).1 = w := by
  obtain ⟨k,s,g,d,q⟩ := u
  rcases q.rest with ⟨rfl,rfl⟩|⟨l,m,rfl⟩
  · rw [← q.choice.unique (choose _ _)] at a
    have d : ¬waiting (route A o n k) := by rw [q.base];simp [waiting,a]
    rw [frozen d q.path.bound,q.base]
  rw [← (q.choice.later l.small m).unique (choose _ _)] at a
  exact (l.small.ne a).elim

end NR15.Solo
