import FastLDMI.Arms.Restore.Scale
import FastLDMI.Arms.Coordinates.Inspect

/-! # Charged reconstruction of the unused residue of a selected site

The pivot mask is common to all selected sites. The old zone is a
stored sparse list; the new matrix and the projective row are given by
indexed cells on the residual part.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}

open Coordinates Dag Scalar

variable {d : Axis V} {n : ℕ}

def dropSelected (D : Finset V) : List V → Measured (List V)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i :: l =>
    let r := dropSelected D l
    if i ∈ D then ⟨r.result,r.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read]⟩
    else ⟨i::r.result,r.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,
      .write,.write,.add,.write]⟩

omit [Fintype V] in
theorem drop_result (D : Finset V) (l : List V) :
    (dropSelected D l).result = l.filter (fun i => decide (i ∉ D)) ∧
      (dropSelected D l).time ≤ 3+12*l.length := by
  induction l with
  | nil => simp [dropSelected,steps]
  | cons i l ih =>
    obtain ⟨a,b⟩ := ih
    by_cases z : i ∈ D <;> simp [dropSelected,z,a,steps] <;> omega

omit [Fintype V] in
theorem drop_order (d : Axis V) (D s : Finset V) :
    (dropSelected D (order d s)).result = order d (s \ D) := by
  rw [(drop_result _ _).1,order,order,List.filter_filter]
  simp [Bool.and_comm]

variable [DecidableEq K]

inductive Regroup (d : Axis V) (h : V → V) (C : Matrix V V K)
    (D : Finset V) (X : Site V K) (f : V → K) : Finset V → ℕ → Prop
  | scan {M m} : (dropSelected D (order d X.zone)).result = order d (X.zone \ D) →
      Inspect d h C (X.zone \ D) f M m →
      Regroup d h C D X f M.rest
        ((dropSelected D (order d X.zone)).time + m +
          steps [.read,.jump,.read,.jump,.read,.read,.write])

theorem regroup (d : Axis V) (f : V → K) (c : Clean h C (X.zone \ D)) :
    ∃ R n, Regroup d h C D X f R n := by
  obtain ⟨_,_,e⟩ := inspected d f c
  exact ⟨_,_,.scan (drop_order _ _ _) e⟩

theorem Regroup.correct (w : Regroup d h C D X f s n)
    (c : Clean h C (X.zone \ D))
    (e : SameLine (X.zone \ D) f g) :
    Surveyed h C D X g s ∧ n ≤ 44000*(X.zone.card+1)^2 := by
  cases w with
  | scan _ p =>
    obtain ⟨q,y⟩ := p.correct c
    refine ⟨⟨_,_,_,survey_line e q.survey,q.left⟩,?_⟩
    have u := (drop_result D (order d X.zone)).2
    rw [length_order] at u
    have t := card_le_card (sdiff_subset (s := X.zone) (t := D))
    simp only [steps,List.length_cons,List.length_nil]
    nlinarith

end FastLDMI.Arms.Restore
