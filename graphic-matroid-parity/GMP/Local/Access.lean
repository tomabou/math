import GMP.Local.Separation
import GMP.Local.Reader

/-!
# From a stored physical label to an original-coordinate functional

The price restriction holds between a child and its exterior even
when the replacement name at the exterior position uses two units.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

noncomputable def gauge (z : Node n m) (R : SignalSpace n m) :=
  glyph (h.code z) ⬝ᵥ (h.K0 *ᵥ R)

noncomputable def amount (z : Node n m) (C : SignalSpace n m) :=
  h.gauge z (h.coefficients C)

theorem gauge_add (z : Node n m) (C E : SignalSpace n m) :
    h.gauge z (C + E) = h.gauge z C + h.gauge z E := by
  simp only [gauge,Matrix.mulVec_add,dotProduct_add]

theorem gauge_scale (z : Node n m) (r : Bit) (C : SignalSpace n m) :
    h.gauge z (r • C) = r * h.gauge z C := by
  rw [gauge,gauge,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem amount_major (run : Change.Lineage G.matrix s t h.code) (z : Node n m)
    (v : h.InsideSignal i Q C) (kill : h.Killed C) :
    h.amount z C = h.gauge z (h.majorPart C) := by
  rw [amount,show h.coefficients C = _ from funext (h.concentrate run (h.carrier_inside v) kill)]

theorem amount_eq (z : Node n m) (C : SignalSpace n m) :
    h.amount z C = ∑ x, C x * h.gauge z (glyph (h.code x)) := by
  have eq : h.coefficients C = ∑ x, C x • glyph (h.code x) := by
    funext y
    simp only [coefficients,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [amount,eq]
  simp only [gauge,Matrix.mulVec_sum,dotProduct_sum,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem apart (mj : j ∈ h.children i) (mz : z ∈ h.members i)
    (off : z ∉ h.members j) (mx : x ∈ h.members j) : h.direct i z x := by
  refine ⟨mz,(h.mem_children.mp mj).2.1.1 mx,?_⟩
  intro u mu zu xu
  have eq : j = u := of_not_not (fun ne =>
    disjoint_left.mp (h.child_disjoint mj mu ne) mx xu)
  exact off (eq ▸ zu)

theorem external_zero (run : Change.Lineage G.matrix s t h.code)
    (hi : h.family.keep k i) (mj : j ∈ h.children i) (mz : z ∈ h.members i)
    (off : z ∉ h.members j) (mx : x ∈ h.members j)
    (low : h.level x + h.level z < h.day i) : h.gauge z (glyph (h.code x)) = 0 := by
  obtain ⟨E,_,kill,eq,supp⟩ := h.lower_unit run (h.mem_children.mp mj).1 mx
  rw [gauge,← eq]
  apply h.no_meeting run hi _ kill
  refine ⟨mz,fun y nz => ?_⟩
  obtain ⟨my,le⟩ := supp _ nz
  exact ⟨h.apart mj mz off my,by omega⟩

end GMP.Panels.FrozenChart
