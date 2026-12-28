import GMP.Local.Seat

/-!
# Where an original coordinate can read the kernel coefficient

At date D and height t it suffices to retain positions at levels
at least min(t,D−t). In particular we need no array of the retired
heads or of the intermediate physical codes.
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

def ReaderBand (i : ℕ) (Q : UMP.Selection m) (x : Node n m) :=
  x ∈ h.members i ∧ (h.target i Q ≤ h.level x ∨ h.day i ≤ h.target i Q + h.level x)

def WitnessArea (i : ℕ) (Q : UMP.Selection m) (x : Node n m) :=
  (h.exposedHere i x ∧ h.level x = h.target i Q) ∨
    ∃ j ∈ h.children i, x ∈ h.members j ∧ h.day i ≤ h.target i Q + h.base j

theorem reader_area (a : h.WitnessArea i Q x) : h.ReaderBand i Q x := by
  rcases a with ⟨l,eq⟩|⟨j,m,mx,lt⟩
  · exact ⟨l.1,.inl eq.ge⟩
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
  have b := (h.range hj.1 mx).2.1
  exact ⟨sub.1 mx,.inr (by omega)⟩

theorem direct_neighbors (hi : h.family.keep k i) (me : e ∈ t.dummy)
    (direct : h.exposedHere i e.2) (eq : h.level e.2 = h.target i Q)
    (ne : y ≠ e.2) (adj : Adj t.A e.1 y) : h.WitnessArea i Q y := by
  have here := h.guarded.closed e me _ (h.frame.date.member hi.1)
    _ direct.1 (h.walls.own _ me)
  have my := (h.walls.fence _ (h.frame.date.member hi.1) _ me here y adj).resolve_right ne
  by_cases sub : ∃ j ∈ h.children i, e.1 ∈ h.members j
  · obtain ⟨j,m,tj⟩ := sub
    have hj := (h.mem_children.mp m).1
    have b := (h.outside_tip hj tj (direct.2 j m) (h.walls.own _ me) ⟨_,me,rfl⟩).2
    have d := h.incoming hi m (b ▸ direct.1)
    rw [← b] at d
    exact .inr ⟨j,m,(h.walls.fence _ (h.frame.date.member hj.1) e me tj y adj).resolve_right ne,
      by omega⟩
  push Not at sub
  have exposed : h.exposedHere i e.1 := ⟨here,sub⟩
  have l := h.complementary hi me exposed direct.1 (h.walls.own _ me)
  have r := h.complementary hi me exposed my adj
  refine .inl ⟨⟨my,?_⟩,by omega⟩
  intro j m mem
  exact sub _ m (h.guarded.closed e me _ (h.frame.date.member (h.mem_children.mp m).1.1) y mem adj)

theorem area_next (hi : h.family.keep k i) (me : e ∈ t.dummy) (a : h.WitnessArea i Q e.2)
    (ne : y ≠ e.2) (adj : Adj t.A e.1 y) : h.WitnessArea i Q y := by
  rcases a with ⟨direct,eq⟩|⟨j,m,mem,le⟩
  · exact h.direct_neighbors hi me direct eq ne adj
  have cut := h.frame.date.member (h.mem_children.mp m).1.1
  have tip := h.guarded.closed e me _ cut _ mem (h.walls.own _ me)
  exact .inr ⟨j,m,(h.walls.fence _ cut e me tip y adj).resolve_right ne,le⟩

end GMP.Panels.FrozenChart
