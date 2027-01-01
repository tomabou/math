import FastLDMI.Window.Warm.Retained

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}

/-! # A free lead can never become a correction source -/

def Protected (D : Data V K) (s : State V K) (i : V) :=
  s.free D i ∧ ∀ j, 0 < s.stamp j → s.side j ≠ i

namespace Protected

omit [Fintype V] [DecidableEq V] [DecidableEq K] in
theorem unchanged (x : Protected D s i) : ¬ extra s (some i) := by
  rintro ⟨j,l,_,e,_⟩; exact x.2 _ l e

omit [DecidableEq K] in
theorem merge {x y : V} (w : s.Shape D) (u : Protected D s i) :
    Protected D (s.merge x y) i := by
  have a : s.tag y ≠ i := by
    intro e
    apply u.1.ne w
    rw [← e,w.fix]
  refine ⟨?_,u.2⟩
  by_cases z : s.tag i = s.tag x
  · right; simp [State.merge,State.join,State.mode,z,a]
  by_cases b : s.tag i = s.tag y
  · right; simp [State.merge,State.join,State.mode,z,b,a]
  simpa only [State.free,State.mode,State.merge,State.join,if_neg z,if_neg b] using u.1

theorem next (w : s.Valid M) (u : Protected D s i) (z : s.Next D (some t)) :
    Protected D t i := by
  cases z with
  | wake j x =>
    refine ⟨?_,u.2⟩
    obtain ⟨a,b⟩ := w.no_change x u.1.active
    rw [State.free,a,b]; exact u.1
  | commit j =>
    refine ⟨u.1,?_⟩
    intro k x
    by_cases t : k = j
    · subst k
      have r : s.tag j ≠ i := by
        intro e; apply u.1.ne w.shape; rw [← e,w.shape.fix]
      simpa only [State.commit,if_pos rfl] using r
    rw [State.stamp_old t] at x
    simpa [State.commit,t] using u.2 _ x
  | resolve j a =>
    simp only [State.resolve,State.up]
    split_ifs <;> exact u.merge w.shape

theorem advance (w : s.Valid M) (u : Protected D s i) (z : Evolve D s t) : Protected D t i := by
  suffices r : t.Valid M ∧ Protected D t i from r.2
  induction z with
  | refl => exact ⟨w,u⟩
  | tail _ b ih => exact ⟨(ih.1.advance b).1,ih.2.next ih.1 b⟩

end Protected

theorem Evolve.full (w : s.Valid M) (x : s.mode i = .full) (z : Evolve D s t) :
    t.mode i = .full := by
  suffices r : t.Valid M ∧ t.mode i = .full from r.2
  induction z with
  | refl => exact ⟨w,x⟩
  | @tail s₁ t₁ _ b ih =>
    refine ⟨(ih.1.advance b).1,?_⟩
    cases b with
    | wake j v => exact (ih.1.no_change v (by simp [State.active,ih.2] : s₁.active i)).2.trans ih.2
    | commit => exact ih.2
    | resolve j a =>
      have k (l r : V) : (s₁.merge l r).mode i = .full := by
        simp only [State.merge,State.join,State.mode]
        split_ifs <;> first | rfl | exact ih.2 | contradiction
      simp only [State.resolve,State.up]
      split_ifs <;> exact k _ _

end
end FastLDMI.Gliding
