import NR15.Tier.SyStamp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F] {f : Forecast F} {o w : State F}

def Message (f : Forecast F) (t : ℕ) :=
  ∃ i, i ≤ 5 ∧ time (f i).1 = t

theorem Visit.signal (u : Visit A o n w) (v : Pick A w h) (a : Legal A w h e)
    (y : time w + e < n) (p : time w < t) (b : t ≤ time w + e) :
    Message (route A o n) t ↔ t = time w + e ∧ Event A w h e := by
  obtain ⟨l,z⟩ := u.local_time v a y
  obtain ⟨k,s,g,d,q⟩ := u
  rw [q.path.current] at l z
  obtain ⟨r,m,_⟩ := q.add v a
  rw [q.time_eq] at y
  have x : k < 5 := q.rank₀.trans_lt (by
    unfold rank
    have := r.small
    split_ifs <;> omega)
  have f₀ : waiting (route A o n k) := by
    rw [q.base]
    exact ⟨r.small,r.pos.trans_le (r.duration_eq (n:=n) (by omega)).1⟩
  constructor
  · rintro ⟨i,u,h⟩
    rcases le_or_gt i k with h₁|h₁
    · have q₁ : time (route A o n i).1 ≤ time (route A o n k).1 := stamps A o n h₁
      exact (p.not_ge (h ▸ q₁.trans q.path.here.1)).elim
    have t₁ : time (route A o n (k+1)).1 ≤ time (route A o n i).1 := stamps A o n h₁
    rw [route_go f₀,h] at t₁
    exact ⟨le_antisymm b (l.trans t₁),z.mp (le_antisymm l (t₁.trans b))⟩
  rintro ⟨h,j⟩
  exact ⟨k+1,x,(route_go f₀).trans ((z.mpr j).symm.trans h.symm)⟩

theorem Visit.decode (u : Visit A o n w) (k : (mode A w).1 ≠ 3) :
    enter (route A o n) (time w) < 5 := by
  obtain ⟨i,s,g,d,q⟩ := u
  have h : g.1 < 3 := by
    rcases q.rest with ⟨rfl,rfl⟩|⟨l,p,rfl⟩
    · rw [← q.choice.unique (choose A w)] at k
      have a (m : Mode F) (e : Pick A w m) (d : m.1 ≠ 3) : m.1 < 3 := by cases e <;> simp_all
      exact a _ q.choice k
    exact l.small
  rw [q.path.slot]
  exact q.rank₀.trans_lt (by unfold rank;split_ifs <;> omega)

end NR15.Solo
