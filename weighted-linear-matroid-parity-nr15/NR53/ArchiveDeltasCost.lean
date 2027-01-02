import NR53.ArchiveCost
import NR53.ArchivePrior

/-! A single delta update is fixed work. Decode the query via bisection with a scalar key, followed by two scalar reads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}

variable [DecidableEq F]

theorem fixed_running {d : X → Deltas F} (h : Fixed F d) :
    Fixed F (fun x => running (d x)) :=
  Fixed.by_test (h.fst.eq (.num 0)) (.lit 0) (h.snd.get (h.fst.dec (.num 1))).snd.snd

theorem fixed_update {d : X → Deltas F} {k : X → ℕ} {a : X → F}
    (h : Fixed F d) (m : Fixed F k) (b : Fixed F a) :
    Fixed F (fun x => update (d x) (k x) (a x)) :=
  Fixed.by_test b.isZero h (fixed_snoc h (m.pair (b.pair ((fixed_running h).add b))))

end NR53.Front.Archive
