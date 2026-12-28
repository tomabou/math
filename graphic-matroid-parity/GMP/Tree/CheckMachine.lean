import GMP.Tree.Machine

/-!
# Scalar syntax of a traversal iteration
-/

namespace GMP.Tree.Machine

open GMP.Cost GMP.Reduction.ArrayCode

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedEnter : Checked F (fun z : ℕ × ℕ × ℕ × Machine =>
    enter z.1 z.2.1 z.2.2.1 z.2.2.2) := by certify_cost

theorem checkedClose : Checked F (fun z : ℕ × Machine => close z.1 z.2) := by certify_cost

theorem checkedAdvance : Checked F (fun z : ℕ × Machine => advance z.1 z.2) := by certify_cost

theorem exprFresh : Expr F (fun z : ℕ × Array Node × ℕ => fresh z.1 z.2.1 z.2.2) := by
  certify_cost

theorem checkedDescend : Checked F (fun z : ℕ × Arc × Machine => descend z.1 z.2.1 z.2.2) := by
  have mv : Move F (fun z : ℕ × Arc × Machine =>
      ((z.1,z.2.1),z.2.1.2.2,z.2.2)) := by certify_cost
  have next : Checked F (fun z : (ℕ × Arc) × Machine =>
      branch (fresh z.1.1 z.2.nodes z.1.2.1)
        (fun _ => enter z.2.left z.1.2.1 z.1.2.2.1 z.2)
        (fun _ => ret z.2)) := by certify_cost
  exact .pipe (.input mv (.frame checkedAdvance)) next

theorem checkedCandidate : Checked F (fun z : ℕ × ℕ × Machine =>
    candidate z.1 z.2.1 z.2.2) := by certify_cost

theorem checkedInspect : Checked F (fun z : ℕ × Machine => inspect z.1 z.2) := by
  unfold inspect
  apply letChecked
  · certify_cost
  apply Checked.branch
  · certify_cost
  · exact .input .fst checkedClose
  · apply letChecked
    · certify_cost
    have mv : Move F (fun z : ((ℕ × Machine) × ℕ) × Arc =>
      (z.1.1.1,z.2,z.1.1.2)) := by certify_cost
    exact .input mv checkedDescend

theorem checkedStep : Checked F (fun z : ℕ × ℕ × Machine => step z.1 z.2.1 z.2.2) := by
  unfold step
  apply Checked.branch
  · certify_cost
  · exact checkedCandidate
  · exact .input (.split .arg .snd) checkedInspect

end GMP.Tree.Machine
