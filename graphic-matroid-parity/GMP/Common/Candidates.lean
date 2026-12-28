import GMP.Common.Owner
import GMP.Panels.KeyZone

/-!
# At most one active cut per shell and rectangle

Permitted positions at the target height force each candidate
to contain the same current terminal. Nested candidates coincide.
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

namespace Bag

variable {h} (B : h.Bag) {d : ℕ} {r : ℕ → Node n m}

structure Candidate (d : ℕ) (J : h.Peak) (i : ℕ) : Prop where
  mark : h.MarkerAt d i
  part : h.members i ⊆ h.members J.val
  paid : d ≤ B.height J
  permit : ∃ x ∈ h.members i, B.permits J x

theorem candidate_of (on : h.Switch x i) (lv : d + h.level x = 2*k+1)
    (out : h.BoundaryName r i x u) (nz : u ≠ 0)
    (inside : x ∈ h.members J.val) (paid : d ≤ B.height J)
    (ok : B.permits J x) : B.Candidate d J i :=
  ⟨(h.at_marker on lv out nz).1,h.direct_least on.2.2.1 on.2.2.2 (h.peak J).1 inside,
    paid, x,on.2.2.2.1,ok⟩

namespace Candidate

variable {B}

theorem before (w : B.Candidate d J i) : h.base J.val < d := by
  have l := h.base_le (h.peak J).1 w.mark.1 w.part
  have r := w.mark.gap
  omega

theorem used (w : B.Candidate d J i) : 0 < B.count (.inl J) :=
  by
    have a := w.before.trans_le w.paid
    unfold height at a
    omega

theorem holds (w : B.Candidate d J i) : B.anchor J w.used ∈ h.members i := by
  by_cases same : h.members J.val ⊆ h.members i
  · exact same (mem_inter.mp (B.anchor_mem w.used)).1
  have price := w.mark.gap
  have paid := w.paid
  obtain ⟨x,inside,permit⟩ := w.permit
  exact permit w.used ⟨i,w.mark.1,w.part,same⟩ inside
    (show h.base i < B.height J by omega)

theorem unique (w : B.Candidate d J i) (v : B.Candidate d J j) : i = j :=
  w.mark.shared v.mark w.holds v.holds

end Candidate

end Bag
end GMP.Panels.FrozenChart
