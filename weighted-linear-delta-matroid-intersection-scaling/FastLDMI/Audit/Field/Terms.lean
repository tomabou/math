import FastLDMI.Arms.TJ.Shield.Omit

/-! Scalar expansion of the term comparison used by the many-source
projection. A label carries recovery data which the comparison never reads.
An internal node pays for two shape reads and dispatches, four field reads,
four child reads, two subtractions and two zero tests, three Boolean
combinations and one output. The Boolean operations on resident register
values are one comparison/branch each. -/
namespace FastLDMI.Arms.TJ.Shield.Zero
open Dag
noncomputable section

variable {I K : Type} [LinearOrder I] [Field K] [DecidableEq K]

def same : Term I K → Term I K → Measured Bool
  | .read i,.read j => ⟨decide (i = j),steps [.read,.jump,.read,.jump,.read,.read,.jump,.write]⟩
  | .mix a x b y,.mix c u d v =>
    let p := same x u
    let q := same y v
    ⟨decide (a-c=0) && p.result && decide (b-d=0) && q.result,
      p.time+q.time+steps [
        .read,.jump,.read,.jump,
        .read,.read,.add,.jump,.read,.read,.add,.jump,
        .read,.read,.read,.read,.jump,.jump,.jump,.write]⟩
  | _,_ => ⟨false,steps [.read,.jump,.read,.jump,.write]⟩

theorem same_eq (x z : Term I K) : same x z = sameTerm x z := by
  induction x generalizing z with
  | read => cases z <;> rfl
  | mix a x b y ix iy =>
    cases z with
    | read => rfl
    | mix c u d v =>
      rw [same,sameTerm,ix u,iy v]
      have h (a b : K) : decide (a-b=0) = decide (a=b) := by simp [sub_eq_zero]
      rw [h,h];rfl

def search (x : Term I K) : List (Label I K) → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | w::r =>
    let a := same x w.2.f
    let b := search x r
    ⟨a.result || b.result,a.time+b.time+
      steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.write]⟩

theorem search_eq (x : Term I K) (r : List (Label I K)) : search x r = contains x r := by
  induction r with
  | nil => rfl
  | cons w r h => rw [search,contains,same_eq,h]

def mark (r : List (Label I K)) : List (Label I K) → ℕ → Measured (ℕ → Bool)
  | [],_ => ⟨fun _ => false,steps [.read,.jump,.write]⟩
  | w::l,i =>
    let y := mark r l (i+1)
    let k := search w.2.f r
    ⟨Function.update y.result i (!k.result),y.time+k.time+
      steps [.read,.jump,.read,.add,.jump,.read,.read,.read,.jump,.read,.read,.write]⟩

theorem mark_eq (r l : List (Label I K)) (i : ℕ) : mark r l i = omitAt r l i := by
  induction l generalizing i with
  | nil => rfl
  | cons w l h => rw [mark,omitAt,search_eq,h]

end
end FastLDMI.Arms.TJ.Shield.Zero
