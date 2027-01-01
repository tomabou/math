import FastLDMI.Window.Warm.Start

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
variable {y y₁ : Notebook V K}

namespace Front
variable (h : Front C z E M q c p κ n P R s y) (α : (C.plan z E).FirstUp n i)
include h

theorem no_tasks (j : V) (b : j ∈ P) (e : s.starts j ∨ s.waits D j) : False :=
  e.elim (h.clean.quiet _ b) (h.clean.done _ b)

include α

theorem hub (j : V) (a : j ∈ P ∪ C.grants z i) : D.hub j ∈ P ∪ C.grants z i :=
  mem_union.mpr ((mem_union.mp a).imp (h.clean.hub _) (h.book.fixed _ α.active _))

theorem remains (w : d.Plays D s (raiseSet R (C.issue z i).value (C.burst i)) p)
    (a : C.burst i = false → s.active i) :
    Preview C z E M q c p P R i s s d := by
  have u := h.operating.region
  refine ⟨Evolve.stay _ _,⟨h.operating.context,w,⟨h.hub α,
    fun j x => mem_union_left _ (u.active j x),fun j x => mem_union_left _ (u.side j x),
    fun j x => mem_union_left _ (u.lead j x),?_⟩⟩,?_,
    fun m => h.active_hold α m (a m),Progress.same _ _⟩
  · intro j m y
    rw [raiseSet]
    split
    · exact mem_union.mpr ((mem_union.mp m).imp_left fun e => u.support _ e y)
    rename_i n
    have e : C.burst i = false := Bool.eq_false_iff.mpr n
    apply u.support _ _ y
    apply (mem_union.mp m).resolve_right
    intro k
    have mk := h.book.offered.owned _ α.active _ k
    have r := (h.book.protect _ ((h.book.same mk).trans e)).1
    have g := h.clean.valid.star_tag (r.trans (mk.trans (h.book.protect _ e).1.symm))
    exact a e ((State.has_tag g).1.symm.trans y)
  intro j m t
  exact List.mem_toFinset.mp ((mem_union.mp m).resolve_left (fun k => h.no_tasks _ k t))

theorem woken (a : C.burst i = false) (x : s.mode i = .off) :
    Preview C z E M q c p P R i s (s.wake D (z.target i))
      (y.state.wake D.hub (z.target i) (Desk.record s (z.target i))
        (Desk.record s (D.hub (z.target i)))).value := by
  have v := h.clean.valid
  have w := (h.old_parent α a x).1
  have b := h.book.ordered.assigned _ α.active
  have t : z.target i ∈ C.grants z i := by rw [Clerk.couple _ _ a];simp
  have e : s.Next D (some (s.wake D (z.target i))) := .wake _ w
  have k (j) (m : j ∈ P) : D.hub j ≠ D.hub (z.target i) := by
    intro r
    exact h.off a x _ (by rw [← h.book.outward j,r,h.book.outward,b]) m
  have u := h.operating.region
  refine ⟨Evolve.step e,⟨h.operating.context.next e,?_,⟨h.hub α,?_,
      fun j x => mem_union_left _ (u.side j x),fun j x => mem_union_left _ (u.lead j x),?_⟩⟩,
    ?_,fun _ => h.woken_hold α a x,?_⟩
  · rw [a]; exact h.operating.program.awaken v w
  · intro j m
    by_cases z₁ : D.hub j = D.hub (z.target i)
    · rw [(v.new_state z₁).1,State.keyOf]
      split
      · exact h.hub α _ (mem_union_right _ t)
      exact mem_union_right _ t
    rw [(v.other_state w z₁).1]
    exact mem_union_left _ (u.active _ (by rwa [State.active,(v.other_state w z₁).2] at m))
  · intro j m o
    rw [a]
    apply u.support _ _ (v.wake_live w o)
    apply (mem_union.mp m).resolve_right
    intro r
    have g := (h.book.offered.owned _ α.active _ r).trans b.symm
    have j₀ := h.book.protect _ ((h.book.same b).trans a)
    have j₁ := h.book.protect _ ((h.book.same g).trans ((h.book.same b).trans a))
    rw [(v.new_state (j₁.1.trans (g.trans j₀.1.symm))).2,State.kindOf] at o
    split at o <;> contradiction
  · intro j m r
    apply List.mem_toFinset.mp
    apply (mem_union.mp m).resolve_left
    intro y
    obtain ⟨d,b⟩ := v.other_state w (k j y)
    apply h.no_tasks _ y
    rcases r with r|r
    · exact .inl ⟨b.symm.trans r.1,r.2⟩
    have n := r.2
    rw [State.free,d,b] at n
    exact .inr ⟨r.1,n⟩
  intro A B
  have r := Power.star (l := []) (a := A) (b := B) v w (by simp) (by simp)
  exact ⟨by omega,le_rfl⟩

end Front

end
end FastLDMI.Gliding
