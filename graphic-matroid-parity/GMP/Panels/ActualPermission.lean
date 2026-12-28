import GMP.Panels.Permission
import GMP.Panels.NoDirect

/-!
# Permitted exits on actual shell coordinates

The abstract permission rule is instantiated with the exact target
levels, internal pair sets and the non-tip projection. No linear
independence hypothesis is needed in this instantiation.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open scoped Classical

def description (i : ℕ) : Permission.Desc (Fin m) (Node n m) :=
  ⟨h.base i,h.pairs i,fun x => x ∈ h.members i⟩

noncomputable def visible (i : ℕ) (Q : UMP.Selection m) :
    Permission.Stage (Fin m) (Node n m) where
  toDesc := h.description i
  coeff x := if h.isTip x then 0 else h.projected i Q x
  located x nz := by
    split at nz
    · contradiction
    exact (mem_inter.mp (h.projection nz).2.1).1

theorem visible_iff : (h.visible i Q).coeff x ≠ 0 ↔ h.projected i Q x ≠ 0 ∧ ¬h.isTip x := by
  simp [visible,and_comm]

theorem open_visible (nz : h.projected i Q x ≠ 0) (free : ¬t.Sealed x) :
    (h.visible i Q).coeff x ≠ 0 := by
  refine h.visible_iff.mpr ⟨nz,?_⟩
  rintro ⟨e,me,rfl⟩
  exact free (h.tips _ me).2.1

theorem next_link (w : h.Witness i Q) (m : j ∈ h.children i) :
    Permission.Link Q (h.visible i Q) (h.visible j Q) := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
  refine ⟨h.pair_subset sub.1,fun _ a => sub.1 a,w.target_mono hj sub.1,?_,?_⟩
  · intro x nz mx
    obtain ⟨p,nt⟩ := h.visible_iff.mp nz
    have proj := h.propagate w.keep hj sub.1 p mx
    exact ⟨h.occupied hj proj nt,h.inherited w.keep hj sub.1 mx p,h.visible_iff.mpr ⟨proj,nt⟩⟩
  · intro u eq x nz
    obtain ⟨p,nt⟩ := h.visible_iff.mp nz
    exact h.occupied_child w.keep p nt m ⟨u,eq⟩

theorem deep_link (w : h.Witness i Q) (hj : h.family.keep k j)
    (sub : h.members j ⊂ h.members i) :
    Permission.Link Q (h.visible i Q) (h.visible j Q) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨u,m,s⟩ := h.child_of w.keep hj sub
    obtain ⟨hu,up,_⟩ := h.mem_children.mp m
    have link := h.next_link w m
    by_cases rev : h.members u ⊆ h.members j
    · have eq := h.frame.date.distinct hu.1 hj.1 (Subset.antisymm rev s)
      exact eq ▸ link
    exact link.trans (ih _ (h.before w.keep m) (w.descend hu up.1) ⟨s,rev⟩)

def descendants (i : ℕ) := {j : ℕ // h.family.keep k j ∧ h.members j ⊂ h.members i}

def below (i : ℕ) (j : h.descendants i) : Permission.Desc (Fin m) (Node n m) :=
  h.description j.val

theorem profile (w : h.Witness i Q) : Permission.Profile (h.below i) Q (h.visible i Q) :=
  fun j => ⟨h.visible j.val Q,rfl,h.deep_link w j.property.1 j.property.2⟩

def allowed (i t : ℕ) (x z : Node n m) := Permission.allowed (h.below i) t x z

theorem extension (hi : h.family.keep k i) {R : UMP.Selection m} (sub : Q ⊆ R)
    (old : (h.visible i Q).coeff x ≠ 0) (top : (h.visible i R).coeff y ≠ 0) :
    h.allowed i (h.target i Q) x y :=
  (h.profile (h.witness hi (h.visible_iff.mp old).1)).extension
    (h.profile (h.witness hi (h.visible_iff.mp top).1)) rfl sub old top

theorem support_allowed (hi : h.family.keep k i) {z : Node n m} {l : ℕ}
    (permit : h.allowed i l z x)
    (chosen : (h.visible i Q).coeff x ≠ 0) (top : (h.visible i Q).coeff y ≠ 0) :
    h.allowed i l z y :=
  (h.profile (h.witness hi (h.visible_iff.mp chosen).1)).support top chosen permit

end GMP.Panels.FrozenChart
