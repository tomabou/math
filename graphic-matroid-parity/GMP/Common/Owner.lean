import GMP.Common.Names
import GMP.Panels.BagBound

/-!
# Assigning a boundary name to a unique rectangle

The condition for a nonzero boundary name is independent of the
current realisation. It makes the base of the cut strictly smaller
than the level at which the second name is needed.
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
open GMP.Search.Names

variable {d d' : ℕ} {r : ℕ → Node n m}

def MarkerAt (d i : ℕ) :=
  h.family.keep k i ∧ h.base i + (2*k+1) = h.day i + d

theorem at_marker (on : h.Switch x i) (lv : d + h.level x = 2*k+1)
    (out : h.BoundaryName r i x u) (nz : u ≠ 0) :
    h.MarkerAt d i ∧ u = num (r i) := by
  obtain ⟨eq,p⟩ := out.resolve_left nz
  exact ⟨⟨on.2.2.1,by omega⟩,eq⟩

namespace MarkerAt

variable {h}

theorem unique (w : h.MarkerAt d i) (v : h.MarkerAt d' i) : d = d' :=
  Nat.add_left_cancel (w.2.symm.trans v.2)

theorem gap (w : h.MarkerAt d i) : h.base i + 2 ≤ d := by
  obtain ⟨hi,eq⟩ := w
  unfold day at eq
  rw [(h.frame.date.records _ hi.1).1] at eq
  have := h.past _ (h.frame.date.member hi.1)
  omega

theorem nested (w : h.MarkerAt d i) (v : h.MarkerAt d j)
    (sub : h.members j ⊆ h.members i) : i = j := by
  by_cases rev : h.members i ⊆ h.members j
  · exact h.frame.date.distinct w.1.1 v.1.1 (Subset.antisymm rev sub)
  obtain ⟨u,m,s⟩ := h.child_of w.1 v.1 ⟨sub,rev⟩
  have earlier := (h.monotone_day (h.mem_children.mp m).1.1 v.1.1 s).trans_lt (h.earlier w.1 m)
  have base := h.base_le w.1 v.1 sub
  have a := w.2
  have b := v.2
  omega

theorem shared (w : h.MarkerAt d i) (v : h.MarkerAt d j)
    (a : x ∈ h.members i) (b : x ∈ h.members j) : i = j := by
  rcases h.laminar _ (h.pos w.1) _ (h.pos v.1) x a b with l|r
  · exact (v.nested w l).symm
  exact w.nested v r

end MarkerAt

end GMP.Panels.FrozenChart
