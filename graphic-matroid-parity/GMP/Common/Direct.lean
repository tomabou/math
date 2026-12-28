import GMP.Common.Tagged
import GMP.Panels.FrozenGuard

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

theorem direct_transfer (hi : h.family.keep k i) (here : h.exposedHere i x)
    (me : e ∈ t.dummy) (hit : Adj t.A e.1 x) :
    (h.exposedHere i e.2 ∧ h.level e.2 = h.level x) ∨
      (e = (h.tip i,h.bud i) ∧ h.base i + h.level x = h.day i) := by
  by_cases stay : x = e.2
  · subst x
    exact .inl ⟨here,rfl⟩
  have tip : h.exposedHere i e.1 := by
    refine ⟨h.guarded.closed _ me _ (h.frame.date.member hi.1) _ here.1 hit,?_⟩
    intro j m z
    exact stay ((h.walls.fence _ (h.frame.date.member (h.mem_children.mp m).1.1)
      _ me z _ hit).resolve_left (here.2 _ m))
  have le := h.complementary hi me tip here.1 hit
  by_cases mb : e.2 ∈ h.members i
  · have eq := h.complementary hi me tip mb (h.walls.own _ me)
    refine .inl ⟨⟨mb,?_⟩,Nat.add_left_cancel (eq.trans le.symm)⟩
    intro j m u
    exact tip.2 _ m (h.guarded.closed _ me _ (h.frame.date.member (h.mem_children.mp m).1.1)
      _ u (h.walls.own _ me))
  have eq : e = (h.tip i,h.bud i) := by
    by_contra ne
    exact mb ((h.paired hi.1 me ne).mp tip.1)
  subst e
  exact .inr ⟨rfl,le⟩

end GMP.Panels.FrozenChart
