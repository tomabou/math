import NR53.RescanProgram
import NR53.RescanStash
import NR53.RescanPrivate

/-! A radius certificate is needed only along actual exchanges between observations. -/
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

section

abbrev Scope (F : Type) :=
  (a : Settings) → State F → ℕ → (h : ℕ) →
  Mat F a.1.1 a.1.2 → (Fin a.1.2 → ℤ) → Prices a.1.1 h → Prop

structure InView (Q : Scope F) (a : Settings) (s : State F) (N : ℕ)
    (A : Mat F a.1.1 a.1.2) (w : Fin a.1.2 → ℤ) (L : Prices a.1.1 h) : Prop
    extends Current a A w L s where
  room : Room a s N
  light : Light s N
  scope : Q a s N h A w L

/-- The observer may inspect the actual top-level partition. It need only justify
the radius for open states in the same scope, with the same saved list of IDs. -/
structure Lens (Q : Scope F) (d : Reader F) : Prop where
  low : ∀ {a : Settings} {s : State F} {N h} {A : Mat F a.1.1 a.1.2} {w} {L : Prices a.1.1 h},
    InView Q a s N A w L → a.2.1.2 < a.2.1.1^5 → errorCount a s < radius a
  see : ∀ {a : Settings} {s : State F} {N h} {A : Mat F a.1.1 a.1.2} {w} {L : Prices a.1.1 h},
    InView Q a s N A w L → Open a A w L s → a.2.1.1^5 ≤ a.2.1.2 →
    Radius A w L (selected a s) (live a s) (call a s).1 (visible a) (radius a)
  keep : ∀ {a : Settings} {s : State F} {N h} {A : Mat F a.1.1 a.1.2} {w} {L : Prices a.1.1 h},
    InView Q a s N A w L → Open a A w L s → Q a (update d a s) N h A w L

variable {Q : Scope F}

theorem InView.positive (q : InView Q a s N A w L) : 0 < a.2.1.1 := by
  have z := q.room.row
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e] at z
  simp at z

theorem InView.opened (q : InView Q a s N A w L) (g : Lens Q d)
    (p : 0 < (live a s).card) (b : observeNow a s = false) : Open a A w L s := by
  refine ⟨q.toCurrent,p,?_⟩
  by_cases l : a.2.1.1^5 ≤ a.2.1.2
  · by_contra! t
    simp [observeNow,l,t] at b
  exact g.low q (not_le.mp l)

theorem InView.next (q : InView Q a s N A w L) (g : Lens Q d)
    (v : Decoder k δ d) (j : Open a A w L s) : InView Q a (update d a s) N A w L :=
  ⟨(j.next v).1,q.room.next j v,q.room.thin j v,g.keep q j⟩

theorem InView.leg (q : InView Q a s N A w L) (g : Lens Q d) (v : Decoder k δ d)
    (j : Open a A w L s) (b : a.2.1.1^5 ≤ a.2.1.2) :
    Leg k a.2.1.1 a.2.1.2 A w L (marked a) (visible a) (selected a s) (live a s)
      (selected a (update d a s)) (live a (update d a s)) (call a s) :=
  ⟨rfl,b,j.start,j.entry,j.fits.1.pos,j.nearby,g.see q j b,j.tie v,j.remaining v⟩

end

end NR53.Branched.Rescan.Renew
