import GMP.Time.Search.MiniTouch

/-!
# Correctness and exact work of first-write extraction
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Touch

variable {k x w j : ℕ} {A : Pred} {e : Control} {R : Rel}

theorem seek_spec (g : available e R x k) (h : Shows k w A) :
    Picks k (fun i j => i = x ∧ R x j ∧ A j) (seek (e,w)).1 := by
  obtain ⟨v,r,d,hx⟩ := g
  subst x
  apply (v.selectRank (v.times r h) hx).congr
  intro i _ j hj
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,_,t,rfl,a⟩
    exact ⟨t,a⟩
  exact fun q => ⟨j,hj,q.1,rfl,q.2⟩

theorem erase_spec (g : available e R x k) (h : Shows k w A) (a : j < k) :
    Shows k (erase (e.1,w,j,j)).1 (remove A j) := by
  apply (g.1.erase h a a).congr
  intro i _ u _
  unfold subR dot square remove
  constructor
  · rintro ⟨⟨rfl,q⟩,n⟩
    exact ⟨rfl,q,fun v => n ⟨v,v⟩⟩
  rintro ⟨rfl,q,n⟩
  exact ⟨⟨rfl,q⟩,fun v => n v.1⟩

theorem pulse_spec (g : available e R x k) (h : Shows k w A) :
    Drain.One (Shows k) (Visit k (R x)) (covered k (R x)) (left k) A (pulse (e,w)).1 := by
  have v := seek_spec g h
  cases d : (seek (e,w)).1.1
  · simp only [pulse,Cost.bind,branch,ret,d,Bool.false_eq_true,ite_false]
    exact .halt h (fun j a q p => v.2 d _ g.2.2.2 _ a ⟨rfl,q,p⟩)
  obtain ⟨_,a,_,q,p⟩ := v.1 d
  simp only [pulse,Cost.bind,branch,ret,d,ite_true]
  exact .next (v:=remove A _) (erase_spec g h a) (.hit a q p) (decrease a p)

theorem rule (g : available e R x k) :
    Drain.Rule pulse e (Shows k) (Visit k (R x)) (covered k (R x)) (left k) 52 :=
  ⟨fun h => pulse_spec g h,fun _ => pulse_cost _⟩

theorem run_spec (g : available e R x k) (h : Shows k w A) :
    ∃ m b W d, run (e,w) = (((e,m),b),d) ∧ Shows k m W ∧
      History k (R x) A b.toList W ∧ d ≤ 9+62*(b.size+1) := by
  have bound : left k A < k*k+k*k+1 :=
    Nat.lt_succ_of_le ((remaining_le ..).trans (Nat.le_add_right ..))
  obtain ⟨m,a,u,d,q,z,trace,fee⟩ := (rule g).spec 0 h bound
  refine ⟨m,a,u,5+d+1,?_,z,trace,?_⟩
  · simp only [run,Cost.bind,g.1.pairBudget,q]
  omega

end Touch

end GMP.Search.Mini

