import GMP.Local.Finish

/-!
# Locating the last contribution by a least common ancestor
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

structure Junction (i : ℕ) (x z : Node n m) (j : ℕ) : Prop where
  keep : h.family.keep k j
  sub : h.members j ⊆ h.members i
  meet : h.direct j x z

theorem junction_exists (hi : h.family.keep k i) (mx : x ∈ h.members i) (mz : z ∈ h.members i) :
    ∃ j, h.Junction i x z j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases joint : ∃ j ∈ h.children i, x ∈ h.members j ∧ z ∈ h.members j
    · obtain ⟨j,m,l,r⟩ := joint
      obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
      obtain ⟨u,p⟩ := ih _ (h.before hi m) hj l r
      exact ⟨u,p.keep,p.sub.trans sub.1,p.meet⟩
    exact ⟨i,hi,Subset.rfl,mx,mz,fun j m l r => joint ⟨j,m,l,r⟩⟩

theorem Junction.least {h : FrozenChart G s t k a} (p : h.Junction i x z j) (hu : h.family.keep k u)
    (mx : x ∈ h.members u) (mz : z ∈ h.members u) : h.members j ⊆ h.members u := by
  rcases h.laminar _ (h.pos p.keep) _ (h.pos hu) _ p.meet.1 mx with l|r
  · exact l
  by_contra no
  obtain ⟨b,m,sub⟩ := h.child_of p.keep hu ⟨r,no⟩
  exact p.meet.2.2 _ m (sub mx) (sub mz)

structure Ending (i : ℕ) (Q : UMP.Selection m) (z : Node n m) (j : ℕ) : Prop where
  keep : h.family.keep k j
  sub : h.members j ⊆ h.members i
  mz : z ∈ h.members j
  busy : h.used Q j
  same : h.target j Q = h.target i Q
  stop : h.Stops j Q z

theorem ending (hi : h.family.keep k i) (lit : h.Lit Q)
    (anchor : (h.visible i Q).coeff x ≠ 0) (allow : h.allowed i (h.target i Q) x z)
    (meet : h.Junction i x z j) : h.Ending i Q z j := by
  obtain ⟨nz,nt⟩ := h.visible_iff.mp anchor
  have own := h.propagate hi meet.keep meet.sub nz meet.meet.1
  have here := h.inherited hi meet.keep meet.sub meet.meet.1 nz
  refine ⟨meet.keep,meet.sub,meet.meet.2.1,h.occupied meet.keep own nt,here,?_⟩
  intro u mu used mz
  obtain ⟨hu,down,_⟩ := h.mem_children.mp mu
  have small : h.members u ⊂ h.members i :=
    ⟨down.1.trans meet.sub,fun no => down.2 (meet.sub.trans no)⟩
  have le := (lit _ hi).witness.target_mono hu small.1 used
  have mem : x ∈ h.members u := allow ⟨u,hu,small⟩ mz (lt_of_lt_of_le used le)
  exact meet.meet.2.2 u mu mem mz

end GMP.Panels.FrozenChart
