import GMP.Local.Beacon

/-!
# The innermost occupied set of the same height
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

structure Seat (i : ℕ) (Q : UMP.Selection m) (j : ℕ) : Prop where
  keep : h.family.keep k j
  sub : h.members j ⊆ h.members i
  busy : h.used Q j
  same : h.target j Q = h.target i Q
  last : ∀ r ∈ h.children j, ¬ h.reaches j Q r

theorem find_seat (hi : h.family.keep k i) (busy : h.used Q i) :
    ∃ j, h.Seat i Q j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases found : ∃ j ∈ h.children i, h.reaches i Q j
    · obtain ⟨j,m,used,eq⟩ := found
      obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
      obtain ⟨u,p⟩ := ih j (h.before hi m) hj used
      exact ⟨u,p.keep,p.sub.trans sub.1,p.busy,p.same.trans eq,p.last⟩
    push Not at found
    exact ⟨i,hi,Subset.rfl,busy,rfl,found⟩

namespace Seat

variable {h}

theorem direct (seat : h.Seat i Q j) (hi : h.family.keep k i)
    (on : (h.visible i Q).coeff x ≠ 0) : h.exposedHere j x := by
  obtain ⟨nz,nt⟩ := h.visible_iff.mp on
  have mem := h.child_forced (h.witness hi nz) seat.keep seat.sub on seat.busy seat.same
  have next := h.visible_iff.mpr ⟨h.propagate hi seat.keep seat.sub nz mem,nt⟩
  exact ⟨mem,fun r mr yes => seat.last _ mr ((h.enter_equal seat.keep mr next).mp yes)⟩

theorem contains (seat : h.Seat i Q j) (hi : h.family.keep k i)
    (on : (h.visible i Q).coeff x ≠ 0) (hu : h.family.keep k u)
    (_sub : h.members u ⊆ h.members i) (mx : x ∈ h.members u) : h.members j ⊆ h.members u := by
  have here := seat.direct hi on
  rcases h.laminar _ (h.pos seat.keep) _ (h.pos hu) _ here.1 mx with l|r
  · exact l
  by_contra no
  obtain ⟨p,m,sub⟩ := h.child_of seat.keep hu ⟨r,no⟩
  exact here.2 _ m (sub mx)

theorem unique (a : h.Seat i Q j) (b : h.Seat i Q u) (hi : h.family.keep k i)
    (on : (h.visible i Q).coeff x ≠ 0) : j = u :=
  h.frame.date.distinct a.keep.1 b.keep.1 (Subset.antisymm
    (a.contains hi on b.keep b.sub (b.direct hi on).1)
    (b.contains hi on a.keep a.sub (a.direct hi on).1))

end Seat
end GMP.Panels.FrozenChart
