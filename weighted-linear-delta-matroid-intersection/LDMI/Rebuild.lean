import LDMI.Allowance

/-! One linear loop for the entire regeneration. A step either continues
the same internal search, or releases its label and selects the next
inclusion-minimal old label by a scan. -/
open Finset
namespace LDMI
abbrev Job (V K W : Type*) := Desk V K W × Finset V × V
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {U : V → Menu V} {J S : Finset V} {h : V} {k n : ℕ}
set_option linter.unusedSectionVars false

structure Stored (I : Problem V K W) (x : Desk V K W) : Prop where
  ordinary : Ordinary I x.1
  menu : Equipped I.f x.1 x.2 x.1.d.cuts

def Bottom (r : State V K W) (J : Finset V) (h : V) :=
  J.Nonempty → h ∈ J ∧ ∀ i ∈ J, i ∉ r.d.inside h

def Sweep.job (w : Sweep V) (base : V) (x : Desk V K W) (J : Finset V) : Job V K W :=
  (x,J,w.select (fun h => h ∈ J ∧ ∀ i ∈ J, i ∉ x.1.d.inside h) base)

theorem Pending.bottom (a : Pending I r J U) (w : Sweep V) (base : V) :
    Bottom r J (w.job base (r,U) J).2.2 := by
  intro e
  obtain ⟨h,hh,min⟩ := exists_min_image J (fun h => (r.d.inside h).card) e
  exact w.selected (p := fun h => h ∈ J ∧ ∀ i ∈ J, i ∉ r.d.inside h) base
    ⟨h,hh,fun i hi g => (a.lam.smaller (a.sub hh) (a.sub hi) g).not_ge (min _ hi)⟩

variable [DecidableEq K]

def Sweep.rebuildStep (w : Sweep V) (base : V) (f : Frame V) (_ : ℕ)
    (x : Job V K W) : Job V K W :=
  let h := x.2.2
  let J := x.2.1
  if h ∈ J then
    match w.play base f (.inner h) x.1 with
    | .inr _ => x
    | .inl y =>
      if 0 < y.1.d.q h then (y,J,h)
      else w.job base (y.1.expand f h,y.2) (J.erase h)
  else x

def Sweep.rebuild (w : Sweep V) (base : V) (f : Frame V) (r : State V K W) :=
  (descend (w.rebuildStep base f) (5 * Fintype.card V + 3)
    (w.job base (r,Menu.point) r.d.cuts)).1

theorem Pending.rebuild_aux (a : Pending I r J U) (big : Roomy I.f) (b : Bottom r J h)
    (l : Allowance I r U h k) (fuel : PendingCost r J k < n) (w : Sweep V) (base : V) :
    let y := (descend (w.rebuildStep base I.f) n ((r,U),J,h)).1
    y.1.S = r.S ∧ Stored I y := by
  induction n generalizing r U h k J with
  | zero => omega
  | succ n ih =>
    dsimp only
    by_cases e : J.Nonempty
    · obtain ⟨hh,bt⟩ := b e
      have u := a.start hh bt
      have g := (a.waiting big hh bt).play w base
      rw [descend]
      simp only [Sweep.rebuildStep,if_pos hh]
      cases eq : w.play base I.f (.inner h) (r,U) with
      | inr y =>
        rw [eq] at g
        have imposs : Site.inner h = .all := g.1
        cases imposs
      | inl y =>
        rw [eq] at g
        obtain ⟨D,m,rfl⟩ := g
        obtain ⟨t,p,q⟩ := m.immediate (fun i hi => a.clean i (u.inside_top hi))
        have v : During I r J t.guide h := q.symm ▸ u
        have d := v.stages p
        have z : Updated I D.next J D.t.guide h := d.move D.halt.toForest D.w
        rw [← m.roots]
        dsimp only
        by_cases pos : 0 < D.next.d.q h
        · rw [if_pos pos]
          obtain ⟨k',l',g'⟩ := l.again u m p (d.seeds _ d.now)
          exact ih (z.again pos) (fun _ => ⟨z.now,z.bottom⟩) l' (by omega)
        · rw [if_neg pos]
          have c := z.release (le_antisymm (le_of_not_gt pos) (z.valid.pos h z.cut))
          have drop := z.release_cost k
          have le : PendingCost D.next J k ≤ PendingCost r J k := p.cost J k
          exact ih c (c.bottom w base) (.inl rfl) (by omega)
    · have z := not_nonempty_iff_eq_empty.mp e
      have no : h ∉ J := fun m => e ⟨h,m⟩
      rw [descend_fixed (p := w.rebuildStep base I.f) (x := ((r,U),J,h))
        (fun _ => if_neg no)]
      exact ⟨rfl,a.toOrdinary,a.finished z⟩

theorem Repaired.rebuild (a : Repaired I S r) (big : Roomy I.f)
    (w : Sweep V) (base : V) :
    let x := w.rebuild base I.f r
    x.1.S = r.S ∧ Stored I x := by
  have g := a.pending Menu.point
  exact g.rebuild_aux big (g.bottom w base) (.inl rfl)
    (by unfold PendingCost; have := card_le_univ r.d.cuts; omega) w base

end LDMI
