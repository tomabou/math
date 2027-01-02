import NR53.ArchiveIntervals
import NR53.ArchiveDeltasCost

/-! Elementary arithmetic and reads for the lengths, header and prefix fields. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable {d : Deltas F} {q : Times} {g : Pile F} {z : Mem (Data F)} {a : F}

variable [DecidableEq F]
variable {L K V : X → ℕ} {Q : X → Times}

theorem fixed_longer (a : Fixed F L) (b : Fixed F K) :
    Fixed F (fun x => longer (L x) (K x)) :=
  Fixed.by_test (a.eq (.num 0)) (.num 0) (a.inc b)

theorem fixed_increase {z : X → Summary F} {g : X → F}
    (a : Fixed F z) (h : Fixed F L) (b : Fixed F K) (c : Fixed F V) (d : Fixed F g) :
    Fixed F (fun x => increase (z x) (L x) (K x) (V x) (g x)) :=
  (a.fst.inc c).pair ((a.snd.fst.inc (Fixed.by_test (h.eq b) c (.num 0))).pair
    (a.snd.snd.add d))

theorem fixed_foot {h : X → Pile F} (a : Fixed F h) :
    Fixed F (fun x => foot (h x)) := by
  have l := a.snd.fst
  exact a.fst.pair (Fixed.by_test (l.eq (.num 0))
    ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0)))
    (a.snd.snd.get (l.dec (.num 1))).snd.snd.snd.snd)

end NR53.Front.Archive
