import FastLDMI.Window.Work.Complete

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

/-!
# Frozen prefixes

A new stamp follows every stamp already assigned. All old tests, including
the linear projection onto an old coordinate, retain their previous value.
-/

structure Persists (s t : State V K) : Prop where
  last : s.last ≤ t.last
  stamp : ∀ i, 0 < s.stamp i → t.stamp i = s.stamp i
  fresh : ∀ i, 0 < t.stamp i → ¬ 0 < s.stamp i → s.last < t.stamp i
  vector : ∀ i, 0 < s.stamp i → t.vector i = s.vector i

namespace Persists

omit [Fintype V] in
theorem refl (s : State V K) : Persists s s :=
  ⟨le_rfl,fun _ _ => rfl,fun _ y n => (n y).elim,fun _ _ => rfl⟩

variable (h : Persists s t)
include h

omit [Fintype V] in
theorem grow (x : 0 < s.stamp i) : 0 < t.stamp i := by rwa [h.stamp _ x]

omit [Fintype V] in
theorem trans {u : State V K} (g : Persists t u) : Persists s u := by
  refine ⟨h.last.trans g.last,fun i x => (g.stamp _ (h.grow x)).trans (h.stamp i x),?_,
    fun i x => (g.vector _ (h.grow x)).trans (h.vector i x)⟩
  intro i x n
  by_cases b : 0 < t.stamp i
  · rw [g.stamp i b]; exact h.fresh i b n
  exact lt_of_le_of_lt h.last (g.fresh _ x b)

theorem readout (x : 0 < s.stamp i) (r : V → K) : t.readout r i = s.readout r i := by
  rw [State.readout,State.readout,← State.vector_dot,← State.vector_dot,h.vector i x]

omit [Fintype V] in
theorem known (y : s.known a) : t.known a ∧ t.rank a = s.rank a := by
  cases a
  · exact ⟨t.known_none,rfl⟩
  exact ⟨h.grow y,h.stamp _ y⟩

theorem cutoff (u : s.Valid M) (x : t.known a) : t.rank a ≤ s.last ↔ s.known a := by
  by_cases b : s.known a
  · exact iff_of_true (by rw [(h.known b).2]; exact u.book.bound _) b
  apply iff_of_false _ b
  cases a
  · exact (b s.known_none).elim
  exact (h.fresh _ x b).not_ge

end Persists

theorem persists [DecidableEq K] (x : s.Next D (some t)) : Persists s t := by
  cases x with
  | wake i a => exact ⟨le_rfl,fun _ _ => rfl,fun _ y n => (n y).elim,fun _ _ => rfl⟩
  | resolve i a m v =>
    simp only [State.resolve,State.up,State.merge,State.join]
    split_ifs <;> exact ⟨le_rfl,fun _ _ => rfl,fun _ y n => (n y).elim,fun _ _ => rfl⟩
  | commit i a b =>
    have k : ∀ j, 0 < s.stamp j → j ≠ i := fun j r e => a.1.not_gt (e ▸ r)
    refine ⟨Nat.le_succ _,fun j r => State.stamp_old (k _ r),?_,fun j r => State.vector_old (k _ r)⟩
    intro j y n
    by_cases u : j = i
    · subst j; rw [State.stamp_new]; omega
    exact (n (by rwa [State.stamp_old u] at y)).elim

theorem Evolve.persists [DecidableEq K] (x : Evolve D s t) : Persists s t := by
  induction x with
  | refl => exact Persists.refl _
  | tail _ e v => exact v.trans (Gliding.persists e)

end
end FastLDMI.Gliding
