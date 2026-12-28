import GMP.Panels.SignalMass
import GMP.Panels.Glyph

/-!
# Scan slots that can be combined

The only slots mixed by the change of basis are scanned, keep the
same level, and have identical membership in every positive shell.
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

structure Together (x y : Node n m) : Prop where
  level : h.level x = h.level y
  scan : t.Listed x ↔ t.Listed y
  member : ∀ i, h.family.keep k i → (x ∈ h.members i ↔ y ∈ h.members i)

theorem together_self (x) : h.Together x x := ⟨rfl,Iff.rfl,fun _ _ => Iff.rfl⟩

theorem Together.symm {h : FrozenChart G s t k a} (p : h.Together x y) : h.Together y x :=
  ⟨p.level.symm,p.scan.symm,fun i hi => (p.member i hi).symm⟩

theorem Together.trans {h : FrozenChart G s t k a} (p : h.Together x y) (q : h.Together y z) :
    h.Together x z :=
  ⟨p.level.trans q.level,p.scan.trans q.scan,fun i hi => (p.member i hi).trans (q.member i hi)⟩

theorem direct_least (hi : h.family.keep k i) (here : h.exposedHere i x)
    (hj : h.family.keep k j) (mx : x ∈ h.members j) : h.members i ⊆ h.members j := by
  rcases h.laminar _ (h.pos hi) _ (h.pos hj) _ here.1 mx with l|r
  · exact l
  by_contra no
  obtain ⟨b,m,sub⟩ := h.child_of hi hj ⟨r,no⟩
  exact here.2 b m (sub mx)

theorem direct_unique (hi : h.family.keep k i) (here : h.exposedHere i x)
    (hj : h.family.keep k j) (there : h.exposedHere j x) : i = j :=
  h.frame.date.distinct hi.1 hj.1
    (Subset.antisymm (h.direct_least hi here hj there.1) (h.direct_least hj there hi here.1))

theorem same_region (hi : h.family.keep k i) (here : h.exposedHere i x)
    (there : h.exposedHere i y) (level : h.level y = h.level x)
    (sx : t.Listed x) (sy : t.Listed y) : h.Together x y :=
  ⟨level.symm,iff_of_true sx sy,fun _ hj => ⟨
    fun mx => h.direct_least hi here hj mx there.1,fun my => h.direct_least hi there hj my here.1⟩⟩

theorem Together.scanned {h : FrozenChart G s t k a} {J : h.Peak} (p : h.Together x y)
    (sc : h.scanned J j x) : h.scanned J j y :=
  ⟨(p.member J.val (h.peak J).1).mp sc.1,p.scan.mp sc.2.1,p.level.symm.trans sc.2.2⟩

theorem Together.allowed {h : FrozenChart G s t k a} (p : h.Together x y)
    (ok : h.allowed i u z x) : h.allowed i u z y :=
  fun b mem price => ok b ((p.member b.val b.property.1).mpr mem) price

end GMP.Panels.FrozenChart
