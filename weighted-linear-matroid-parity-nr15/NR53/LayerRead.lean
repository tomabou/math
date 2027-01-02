import NR53.UndoPaid

/-! Two scalar addresses suffice to certify that an endpoint is listed.
Unwritten slots need no sentinel. The array and the stored length validate them. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}
open UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced UMP.HI.Reverse.Heads
open UMP.Frozen (Cross Pivot)
variable {t : UMP.HI.State (Node p r N) F} {f : File F} {H : Finset (Node p r N)}
  {x y : Node p r N} {q : Node p r N × Node p r N} {ds : List (Step2 (Node p r N))}
  {T : UMP.Stored.Packed F J S} {A : Mat F r p}

def listed (u : HI.Frame F) (i : ℕ) :=
  let a := shelves u
  let z := a.2.1 i
  let l := a.1 z.1
  decide (z.2 < l.1) && decide (l.2 z.2 = i)

def heightAt (u : HI.Frame F) (i : ℕ) := ((shelves u).2.1 i).1
def viaParent (u : HI.Frame F) (i : ℕ) := heightAt u (predOf (index u) i)

def label (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) (x : Node p r N) : ℤ :=
  ((cfg J S N).frozen t a).positivePart.level x

omit [Field F] [DecidableEq F] in
theorem label_old (J : Selection p) (S : Selection r) (a : ℕ)
    (lab : t.labeled x = true) :
    label J S t a x = (cfg J S N).height t x := by
  change Model.Status.price a ((cfg J S N).status t x) = _
  rw [status,ite_eq_left lab];rfl

omit [DecidableEq F] in
theorem listed_iff (v : Displays J S N t u) :
    listed u (ident x) = true ↔ t.Listed x := by
  let _ : BEq (Node p r N) := instBEqOfDecidableEq
  simp only [listed,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · let z := (shelves u).2.1 (ident x)
    rintro ⟨h,g⟩
    rw [Contains.arrays v.slots] at h g
    have le : z.2 < (t.vl.bucket z.1).length := h
    rw [Tape.at_id _ _ _ le] at g
    exact ⟨z.1,ident_inj g ▸ List.getElem_mem le⟩
  · rintro ⟨k,m⟩
    have l := List.idxOf_lt_length_iff.mpr m
    rw [Contains.index v.slots _ _ m]
    simp only [Contains.arrays v.slots]
    exact ⟨l, (Tape.at_id _ _ _ l).trans (congrArg ident (List.getElem_idxOf l))⟩

theorem height_eq (v : Displays J S N t u) (h : workset M N t) (m : t.Listed x) :
    heightAt u (ident x) = (cfg J S N).height t x := by
  rw [heightAt,v.slots.seats (source h) m];rfl

theorem parent_eq (v : Displays J S N t u) (h : workset M N t) (cap : 2*p ≤ N)
    (fixed : t.block x = x) (pend : Pending t x) :
    viaParent u (ident x) = (cfg J S N).height t (t.parent x) := by
  rw [viaParent,(v.named h).pred _ fixed]
  exact height_eq v h (listed_parent (source h) (available cap h) pend)

end NR53.Ordinary.HI.Capture
