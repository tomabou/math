import NR53.TieLabPreserved

/-! A decoded compressed exchange preserves the equivalence relation on original pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}

theorem same_owners (q : Open a A w L s) (v : Decoder k δ d) :
    ∀ i j, names a s i = names a s j ↔
      names a (update d a s) i = names a (update d a s) j := by
  have mask : Masks (update d a s).1 (selected a (update d a s)) (live a (update d a s)) :=
    ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩
  exact Restart.ByOwner.preserved q.full q.ordered mask (q.tie v)

/-! The paid row census is sufficient for the radius along an entire session of physical exchanges. -/
/-- The entry state is a proof witness only. Its physical labels need not be retained. -/
structure Entry (a : Settings) (A : Mat F a.1.1 a.1.2) (w : Fin a.1.2 → ℤ)
    (L : Prices a.1.1 h) (y s : State F) : Prop where
  start : Current a A w L y
  shown : visible a = visible (small a y)
  same : ∀ i j, names a y i = names a y j ↔ names a s i = names a s j
  tight : Tight A w L (selected a y) (live a y) (selected a s) (live a s)

def survey (F : Type) [Field F] [DecidableEq F] : Scope F :=
  fun a s _ _ A w L => ∃ y, Entry a A w L y s

theorem enrolled (q : Current a A w L s) (r : Room a s N) (t : Light s N) :
    InView (survey F) (small a s) s N A w L := by
  have q' : Current (small a s) A w L s :=
    ⟨q.valid,q.full,q.ordered,q.sums,q.rows,q.entry⟩
  exact ⟨q',⟨r.row,r.scale,r.span,r.page,r.main⟩,t,
    s,q',rfl,fun _ _ => Iff.rfl,.refl q.valid.basis⟩

theorem Entry.step (e : Entry a A w L y s) (q : Open a A w L s) (v : Decoder k δ d) :
    Entry a A w L y (update d a s) :=
  ⟨e.start,e.shown,fun i j => (e.same i j).trans (same_owners q v i j),e.tight.trans (q.tie v)⟩

theorem Entry.visible_budget (e : Entry a A w L y s) (t : a.2.1.1^5 ≤ a.2.1.2)
    (u : 0 < a.2.1.1) : affordable a s A := by
  have m := e.start.rows
  have h := small_affordable (A:=A) (s:=y) (by omega) t u
  have g : affordable a y A := by
    unfold affordable hidden
    rw [e.shown]
    exact h
  exact g.keep (fun i j => (e.same i j).mp)

end NR53.Branched.Rescan.Renew
