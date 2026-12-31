import NR53.Strand
import UMP.HIWalkPivot

/-! A pivot does not force a rewrite of paths of old labels, including
labels in other descendants of its attachment point. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open UMP.HI UMP.HI.Config
variable {V F : Type} {c : Config V} {s : UMP.HI.State V F}
  {x y z : V} {d : Step2 V} {p q : List V}

variable [DecidableEq V]

omit [DecidableEq V] in
theorem nonempty_path (w : Walks s) (l : s.labeled x = true) : s.path x ≠ [] := by
  obtain ⟨_,eq⟩ := w.ends _ l
  simp [eq]

theorem retained (e : V → ℕ) (w : Walks s) (u : c.Splice s d)
    (l : s.labeled x = true) :
    strand e c (s.liftPath d x) = strand e c (s.path x) := by
  have ne : x ≠ d.tip := (u.fresh _ l).2
  rw [UMP.HI.State.liftPath,ite_eq_right ne]
  split
  next hit =>
    rw [strand_splice _ (nonempty_path w u.anchor) u.bud u.tip,← u.meet _ l hit]
  · rfl

end NR53.Ordinary.HI
