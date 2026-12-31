import NR53.InitLabPeriodUpperStack
import NR53.InitLabPeriodLists
import NR53.UncutSpan

/-! Collapse each virtual cell to its own pivot without merging any exposed pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d e t : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
namespace Projection

section

def joined (root : Fin n → Fin n) (a : Tables) (i : Fin n) : Fin n :=
  if inVirtual a i.val then
    if h : owners a i.val < n then ⟨_,h⟩ else i
  else root i

theorem real (h : inVirtual a i.val ≠ true) : joined root a i = root i := by
  simp only [joined,ite_eq_right h]

variable (q : Verified x C root s) (z : r ≤ n)
include q z

theorem gather (c : Virtual r H x D d j) (h : i ∈ cell x d j) :
    joined root (tables n r D H x) i = j := by
  have m := (in_virtual q z).mpr ⟨j,d,c,h⟩
  simp only [joined,ite_eq_left m,(q.member_data c.1 h r H).2.1,dite_eq_left j.isLt]

theorem visible (fix : ∀ i, root (root i) = root i) (D H : ℕ) (i : Fin n) :
    inVirtual (tables n r D H x) (joined root (tables n r D H x) i).val =
      inVirtual (tables n r D H x) i.val := by
  by_cases h : inVirtual (tables n r D H x) i.val = true
  · obtain ⟨j,d,c,w⟩ := (in_virtual q z).mp h
    rw [gather q z c w,h]
    exact (in_virtual q z).mpr ⟨j,d,c,c.1.held⟩
  rw [real h]
  exact pair_virtual q z (fix i) D H

theorem fibre (fix : ∀ i, root (root i) = root i) (c : Virtual r H x D d j) :
    joined root (tables n r D H x) i = j ↔ i ∈ cell x d j := by
  refine ⟨fun w => ?_,gather q z c⟩
  have h := visible q z fix D H i
  rw [w,(in_virtual q z).mpr ⟨j,d,c,c.1.held⟩] at h
  obtain ⟨k,e,b,l⟩ := (in_virtual q z).mp h.symm
  have o := (gather q z b l).symm.trans w
  exact (q.by_cut c.1).mp (((q.by_cut b.1).mpr l).trans (congrArg Fin.val o))

theorem single (fix : ∀ i, root (root i) = root i)
    (h : inVirtual (tables n r D H x) j.val ≠ true) :
    joined root (tables n r D H x) i = joined root (tables n r D H x) j ↔
      root i = root j := by
  rw [real h]
  constructor
  · intro e
    have m := visible q z fix D H i
    rw [e,pair_virtual q z (fix j) D H] at m
    rwa [real (i:=i) (m ▸ h)] at e
  intro e
  rw [real (i:=i) (by rwa [pair_virtual q z e D H]),e]

end

/-! The internal kernel has already been applied below the cut. An identity card and a zero block realize the virtual leaf. -/
def exposed (C : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (a : Tables) (T : Fin n → Fin n → F) : Matrix (Fin n) (Fin n) F :=
  fun i k => if inVirtual a i.val = true ∧ joined root a i = joined root a k then 0
    else T i ⬝ᵥ C *ᵥ T k

theorem blank (q : Verified x C root s) (z : r ≤ n) (fix : ∀ i, root (root i) = root i)
    (c : Virtual r H x D d j) (T : Fin n → Fin n → F) :
    let a := tables n r D H x
    Phys.Tree (exposed C root a T) (joined root a) (past (trimmed n a x) d)
      j (cell x d j) (axis F) := by
  let L := cell x d j
  let p : Fin n → ℤ := outside x (d+1)
  let t := (past x d j).1
  let a := tables n r D H x
  have g := c.1.held
  have b := virtual_inside (F:=F) (p:=p) g q.odd
  have y : Phys.Tree (exposed C root a T) (joined root a)
      (fun i => virtualPile F i.val j.val t) j L (axis F) := by
    refine .node (v:=axis F) g b.child b.subset (virtual_points F L p s j t) ?_ ?_ ?_
    · intro k h
      rw [virtual_centers g,Set.mem_singleton_iff] at h
      subst k
      rw [virtual_cell g]
      refine .leaf g ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
      · intro i
        rw [gather q z c g]
        exact (fibre q z fix c).symm
      intro i e k w
      exact ite_eq_left ⟨(in_virtual q z).mpr ⟨j,d,c,e⟩,
        (gather q z c e).trans (gather q z c w).symm⟩
    · intro i h k l m
      change i ∈ cell x d j at h
      change k ∈ cell x d j at l
      exact (m (by simp only [virtualPlate,ite_eq_left h,ite_eq_left l])).elim
    intro i h
    rw [Plate.axis_at]
    simp [virtualPlate]
  exact y.change (fun _ e => .inr (visible_card q z c e)) (fun _ _ => rfl)

end Projection

end NR53.Branched.Rescan.Period
