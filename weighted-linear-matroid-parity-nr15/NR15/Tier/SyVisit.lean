import NR15.Tier.SyForecast
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F] {f : Forecast F} {o w : State F}

def Shift (A : ArrayIn F) (s : State F) (g : Mode F) (d : ℕ) (w : State F) :=
  (d = 0 ∧ w = s) ∨
  (Legal A s g d ∧ ¬Event A s g d ∧ w = step s g d)

structure Stop (A : ArrayIn F) (o : State F) (n : ℕ) (w : State F)
    (k : ℕ) (s : State F) (g : Mode F) (d : ℕ) : Prop where
  path : Trail (route A o n) (time w) k
  base : route A o n k = (s,g,duration A s g n)
  rank₀ : k ≤ rank s g
  solid : Solid A s
  choice : Pick A s g
  rest : Shift A s g d w

def Visit (A : ArrayIn F) (o : State F) (n : ℕ) (w : State F) :=
  ∃ k s g d, Stop A o n w k s g d

theorem Visit.seed (a : Solid A o) : Visit A o n o := by
  have p := choose A o
  refine ⟨0,o,mode A o,0,?_,p.ticket_eq,Nat.zero_le _,a,p,.inl ⟨rfl,rfl⟩⟩
  exact ⟨Nat.zero_le _,fun i h => (Nat.not_lt_zero _ h).elim,
    le_rfl,fun h => ((Nat.lt_irrefl _) h).elim⟩

theorem Stop.time_eq (u : Stop A o n w k s g d) : time w = time s + d := by
  rcases u.rest with ⟨rfl,rfl⟩|⟨_,_,rfl⟩ <;> rfl

theorem Stop.read (u : Stop A o n w k s g d) :
    client (route A o n) (time w) = (s,g,duration A s g n) := u.path.current.trans u.base

theorem Visit.read (u : Visit A o n w) :
    partialState (client (route A o n) (time w)) (time w) = w ∧
    partialMode (client (route A o n) (time w)) (time w) = mode A w := by
  obtain ⟨k,s,g,d,q⟩ := u
  rw [q.read,partialState,partialMode]
  rcases q.rest with ⟨rfl,rfl⟩|⟨l,v,rfl⟩
  · simp [q.choice.unique (choose A w)]
  rw [step_time,ite_eq_left (Nat.lt_add_of_pos_right l.pos),
    ite_eq_left (Nat.lt_add_of_pos_right l.pos),Nat.add_sub_cancel_left]
  exact ⟨rfl,(q.choice.later l.small v).unique (choose _ _)⟩

theorem Stop.add (u : Stop A o n w k s g d) (v : Pick A w h) (a : Legal A w h e) :
    Legal A s g (d+e) ∧ (Event A w h e ↔ Event A s g (d+e)) ∧
    step w h e = step s g (d+e) := by
  rcases u.rest with ⟨rfl,rfl⟩|⟨l,p,rfl⟩
  · rw [v.unique u.choice] at a ⊢
    rw [zero_add]
    exact ⟨a,Iff.rfl,rfl⟩
  rw [v.unique (u.choice.later l.small p)] at a ⊢
  exact ⟨l.append p a,event_later l p, step_comp l p⟩

end NR15.Solo
