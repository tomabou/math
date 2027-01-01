import GeneralMatching.Walk.Route

/-! 一回の探索ステップの実行と仕事量の減少。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section
variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}


theorem follow_spec (u : Resources E G) (h : Good E G d X M)
    (x : Due E G X M (τ,.inr e)) :
    ∃ c, Driver.StepOk E G d X M (follow E X τ e) c ∧ 1 ≤ c ∧
      P.follow.time ((E,X),τ,e) ≤ 14000000*square E.1.1*c := by
  have f := P.follow_time E X τ e
  have r := P.route_time E X τ e (tips E X e)
  simp only [follow,route,decide_eq_true_eq]
  rcases x.edge h u with ⟨eq,st⟩|⟨v,b⟩
  · rw [if_pos eq] at r ⊢
    have := P.discard_time E X e
    have := square_pos E.1.1
    exact ⟨1,discard_spec u h st,le_rfl,by rw [Nat.mul_one]; omega⟩
  rw [if_neg b.1.ne] at r ⊢
  obtain ⟨c,g,pos,t⟩ := act_spec u v b
  refine ⟨c,g,pos,?_⟩
  have a := Nat.mul_le_mul_left (square E.1.1) pos
  rw [Nat.mul_one] at a
  have := square_pos E.1.1
  simp only [Nat.mul_assoc] at t ⊢
  omega

theorem works : Driver.Works P.step := by
  intro E G d X M u h pos
  obtain ⟨⟨τ,k⟩,eq,x⟩ := h.next u pos
  have r := P.step_time (E:=E) eq
  have f := P.choose_time E X τ k
  simp only [step,eq,Option.elim,choose]
  cases k with
  | inl i =>
    obtain ⟨v,o,b⟩ := x.node h
    obtain ⟨c,g,pos,t⟩ := expand_spec u v o b
    refine ⟨c,g,pos,?_⟩
    have := Nat.mul_pos (square_pos E.1.1) pos
    simp only [Sum.elim] at f
    simp only [Nat.mul_assoc] at t ⊢
    omega
  | inr e =>
    obtain ⟨c,g,pos,t⟩ := follow_spec u h x
    refine ⟨c,g,pos,?_⟩
    have := Nat.mul_pos (square_pos E.1.1) pos
    simp only [Sum.elim] at f
    simp only [Nat.mul_assoc] at t ⊢
    omega

end
end GM.Walk
