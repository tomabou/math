import NR15.Tier.SyVisit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F] {f : Forecast F} {o w : State F}

theorem Visit.local_time (u : Visit A o n w) (v : Pick A w h) (a : Legal A w h e)
    (y : time w + e < n) :
    time w + e ≤ leave (client (route A o n) (time w)) ∧
    (time w + e = leave (client (route A o n) (time w)) ↔ Event A w h e) := by
  obtain ⟨k,s,g,d,q⟩ := u
  obtain ⟨r,z,_⟩ := q.add v a
  rw [q.read,leave,q.time_eq,add_assoc,add_le_add_iff_left,add_right_inj,z]
  exact r.duration_eq (by rw [q.time_eq] at y;omega)

theorem Visit.next (u : Visit A o n w) (v : Pick A w h) (a : Legal A w h e)
    (y : time w + e < n) (p : Solid A (step w h e)) :
    Visit A o n (step w h e) := by
  obtain ⟨k,s,g,d,q⟩ := u
  obtain ⟨r,z,c⟩ := q.add v a
  rw [q.time_eq] at y
  obtain ⟨l,b⟩ := r.duration_eq (n:=n) (by omega)
  rw [c] at p ⊢
  by_cases m : Event A s g (d+e)
  · have j := choose A (step s g (d+e))
    have v := (b.mpr m).symm
    have x := q.rank₀.trans_lt (progress q.solid q.choice r m j)
    have f₀ : route A o n k = (s,g,d+e) := q.base.trans (by rw [v])
    have f₁ : route A o n (k+1) = ticket A (step s g (d+e)) n := by
      change feed A n (route A o n k) = _
      rw [f₀,feed,ite_eq_left ⟨r.small,r.pos⟩]
      rfl
    refine ⟨k+1,_,_,0,?_,f₁.trans j.ticket_eq,x,p,j,.inl ⟨rfl,rfl⟩⟩
    refine ⟨Nat.le_trans x rank_le,?_,?_⟩
    · intro i h₀
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h₀) with rfl|b
      · rw [f₀];exact ⟨⟨r.small,r.pos⟩,le_rfl⟩
      obtain ⟨w₁,w₂⟩ := q.path.before _ b
      rw [q.time_eq] at w₂
      exact ⟨w₁,w₂.trans (Nat.add_le_add_left (Nat.le_add_right ..) _)⟩
    rw [f₁,j.ticket_eq]
    exact ⟨le_rfl,fun h => ((Nat.lt_irrefl _) h).elim⟩
  refine ⟨k,s,g,d+e,?_,q.base,q.rank₀,q.solid,q.choice,.inr ⟨r,m,rfl⟩⟩
  refine ⟨q.path.bound,?_,?_⟩
  · intro i b
    obtain ⟨w₁,w₂⟩ := q.path.before _ b
    rw [q.time_eq] at w₂
    exact ⟨w₁,w₂.trans (Nat.add_le_add_left (Nat.le_add_right ..) _)⟩
  rw [q.base]
  exact ⟨Nat.le_add_right ..,fun _ =>
    ⟨⟨r.small,r.pos.trans_le l⟩,Nat.add_lt_add_left (l.lt_of_ne (mt b.mp m)) _⟩⟩

end NR15.Solo
