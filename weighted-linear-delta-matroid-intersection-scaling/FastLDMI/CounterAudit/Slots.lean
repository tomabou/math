import FastLDMI.Execution.Steps.Events
import FastLDMI.Pulse.Scalar
import FastLDMI.MM.Core

/-! Signed durations and nonnegative counters share the same integer slot. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

/-- The slot need only change type. Its integer contents stay the same. -/
def retag (x : ℤ) (_ : 0 ≤ x) : ℕ := x.natAbs

theorem retag_value (x : ℤ) (h : 0 ≤ x) : (retag x h : ℤ) = x := by
  unfold retag
  omega

/-- Load one signed scalar, test against zero, branch and write
either a literal zero or the very same word. -/
def clip (x : ℤ) : Evaluation ℕ :=
  let n := if h : x < 0 then 0 else retag x (le_of_not_gt h)
  ⟨n,[.load,.compare,.branch,.store]⟩

theorem clip_ok (x : ℤ) : (clip x).Emits x.toNat 4 := by
  refine ⟨?_,rfl⟩
  simp only [clip,retag]
  split <;> omega

/-- Absolute value includes the subtraction on the negative branch. -/
def magnitude (x : ℤ) : Evaluation ℕ :=
  let n := if h : x < 0 then retag (0-x) (by omega) else retag (x+0) (by omega)
  ⟨n,[.load,.compare,.branch,.literal,.arithmetic,.store]⟩

theorem magnitude_ok (x : ℤ) : (magnitude x).Emits x.natAbs 6 := by
  refine ⟨?_,rfl⟩
  simp only [magnitude,retag]
  split <;> omega

def half (x : ℤ) : Evaluation ℕ :=
  let a := clip (x / 2)
  ⟨a.value,[.load,.literal,.divide] ++ a.events⟩

theorem half_ok (x : ℤ) : (half x).Emits (x / 2).toNat 7 :=
  ⟨(clip_ok _).1,rfl⟩

/-- The branch in Pulse.toNat has a different continuation on each side. -/
def pulseNat (x : ℤ) : Evaluation ℕ :=
  let t : List Steps.Event := [.load,.literal,.compare,.jump,.load,.branch]
  if h : x < 0 then ⟨0,t ++ [.literal]⟩
  else ⟨retag x (le_of_not_gt h),t ++ [.load,.jump,.store]⟩

theorem pulseNat_ok (x : ℤ) :
    (pulseNat x).Emits (Pulse.toNat x).val (Pulse.toNat x).time := by
  rw [Pulse.toNat_val]
  have t : (Pulse.toNat x).time = if x < 0 then 7 else 9 := by
    simp only [Pulse.toNat,Pulse.bind_time,Pulse.intLT,Pulse.test_time,Pulse.ref_time,
      Pulse.scalar,decide_eq_true_eq]
    split <;> rfl
  rw [t]
  by_cases h : x < 0
  · rw [pulseNat,dif_pos h,if_pos h]
    exact ⟨show 0 = x.toNat by omega,rfl⟩
  rw [pulseNat,dif_neg h,if_neg h]
  exact ⟨show retag x (le_of_not_gt h) = x.toNat by unfold retag; omega,rfl⟩

end
end FastLDMI.CounterAudit
