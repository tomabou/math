import NR53.PlainDeskDone

/-! Read a legal chain from the front. A waiting axis without any incoming notice is the first issued axis when the other notices have been exhausted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs.Delayed
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M N : Table F H I} {i j : I} {k l a : H} {x : I → F}
  {A : Set I} {P d : I → Prop} {t r : ℕ} {u v w : Desk F H I}
variable {B : Set I}
variable {s : ℕ}

theorem Chain.uncons (h : Chain R A P u v t) :
    u = v ∨ ∃ z r, Move R A P u z ∧ Chain R A P z v r := by
  induction h with
  | nil => exact Or.inl rfl
  | step _ g ih =>
    right
    rcases ih with rfl|⟨z,r,f,l⟩
    · exact ⟨_,0,g,.nil⟩
    exact ⟨_,_,f,l.step g⟩

theorem pressure_heard (h : Pressure D R u.M u.L u.order i) : Heard D u.L u.order i := by
  obtain ⟨m,y,t,_,v⟩ := h
  exact ⟨m,y,t,v⟩

theorem force_move (b : Competent E u) (f : Waiting R A u i) (g : Dormant R A u)
    (z : ¬Heard D u.L u.order i) (h : Move R A P u v) : v = plain u i := by
  cases h with
  | wake a _ k l => exact (g _ a k ⟨_,_,l.issued,l.hit⟩).elim
  | rise a p c t _ _ =>
    obtain rfl := f _ a p c
    exact (z (pressure_heard t)).elim
  | issue a p c _ _ =>
    obtain rfl := f _ a p c
    simp only [Desk.addAt,quiet_ray b p z,finish,ite_eq_right (quiet_trigger b p c z),plain]

/-! After a forced issue, every cell still sleeping at the preceding state can be charged as an actual test. -/
theorem force_post (b : Competent E u) (f : Waiting R A u i) (g : Dormant R A u)
    (z : ¬Heard D u.L u.order i) (h : Chain R A P u v t)
    (c : ¬u.L.used i) (e : v.L.used i) :
    Move R A P u (plain u i) ∧ ∃ r, Chain R A P (plain u i) v r := by
  rcases h.uncons with rfl | ⟨v',r,p,d⟩
  · exact (c e).elim
  obtain rfl := force_move b f g z p
  exact ⟨p,r,d⟩

end NR53.Skew.Hubs.Delayed
