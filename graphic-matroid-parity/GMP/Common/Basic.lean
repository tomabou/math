import GMP.Common.Region

/-!
# Virtual generators on a prefix of the replacement forest

These definitions specify the new basis without requiring the
evaluation algorithm to construct a full array of vectors.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

/-- Sum of the original-coordinate rows belonging to a signal. -/
noncomputable def coefficients (C : SignalSpace n m) (x : Node n m) :=
  ∑ z, C z * glyph (h.code z) x

/-- The inverse of the replacement forest. Empty labels are suppressed.
A nonzero entry means that the label lies on the old position's path. -/
def Decomposes (x : Node n m) (C : SignalSpace n m) :=
  h.coefficients C = atom x ∧ ∀ z, C z ≠ 0 → glyph (h.code z) ≠ 0

noncomputable def pathMark (x z : Node n m) : Bit :=
  if ∃ C, h.Decomposes x C ∧ C z ≠ 0 then 1 else 0

def limitTo (j : ℕ) (C : SignalSpace n m) (x : Node n m) :=
  if x ∈ h.members j then C x else 0

noncomputable def bundle (i : ℕ) (x : Node n m) : SignalSpace n m :=
  match (h.code x).1 with
  | none => 0
  | some v => h.limitTo i (h.pathMark v)

end GMP.Panels.FrozenChart
