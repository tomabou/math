import NR53.GroveTree
import NR53.GroveCuts
import NR53.RecoverySlots

/-! The recovery accounting tree has at most two vertices per class plus its root. Its augmented coordinate set has linear size. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Contacts Recovery
open scoped Classical
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
namespace Grove
variable {M : Finset I} {A B : K → Finset I} {b : K → Bool} {x y z : K} {i : I} 
  {u v w : K × Bool} (h : Grove M A B b)

section

include h

theorem count : Fintype.card (Vertex K) ≤ 12 * mass (marks K M) := by
  rw [mass,mark_count]
  have e := h.few
  simp only [Vertex,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
  omega

theorem scale : Fintype.card I + 1 ≤ width (Pad I K) ∧
    width (Pad I K) ≤ 12 * (Fintype.card I + 1) := by
  have e := h.few
  have s := card_le_univ M
  simp only [width,Pad,Vertex,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_sum]
  omega

end

/-! Supply the accounting region with all bounds and the exact mass to be written in the recovery register. -/
section
variable {t : K → Option K} (p : ∀ x, Picks M B b x (t x))

include h p

def region (e : Vertex K) : Region where
  I := Pad I K
  H := Vertex K
  M := marks K M
  S := zoneSet M A B b
  Y := chosen M A B b t
  x := e
  cuts := h.cuts p
  small := h.count

theorem size (e : Vertex K) :
    (h.region p e).m = 2*M.card+1 ∧ Fintype.card I + 1 ≤ (h.region p e).N ∧
      (h.region p e).N ≤ 12 * (Fintype.card I + 1) := by
  refine ⟨?_,h.scale⟩
  change (marks K M).card+1 = _
  rw [mark_count,Nat.mul_comm]

theorem root_rows : (h.region p none).c = 2*M.card := by
  change ((zoneSet M A B b none \ chosen M A B b t none) ∩ marks K M).card = _
  rw [zoneSet,chosen,sdiff_empty,univ_inter,mark_count,Nat.mul_comm]

theorem root_span : (h.region p none).d + 1 = (h.region p none).N := by
  change (zoneSet M A B b none \ chosen M A B b t none).card + 1 =
    Fintype.card (Pad I K)+1
  rw [zoneSet,chosen,sdiff_empty,card_univ]

end

end Grove

end NR53.Packing
