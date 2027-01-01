import FastLDMI.Audit.Peak.Specialize

/-!
# One pass to store a page and its support bit

The source fetch is shared between the two assignments. The output's
complement still contains its original data and is never queried by
a scan outside this page's address list.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (x y : Input I K)

variable (f : I → Evaluation K) (old : I → K)

def copy : List I → Evaluation (Page I K)
  | [] => ⟨⟨old,false⟩,[.branch,.literal,.jump]⟩
  | i::is =>
    let t := copy is
    let b := f i
    ⟨⟨Function.update t.value.data i b.value,decide (b.value ≠ 0) || t.value.lit⟩,
      [.branch,.load,.load] ++ t.events ++ b.events ++
        [.zero,.arithmetic,.store,.store,.jump]⟩

omit [Fintype I] in
theorem copied (l : List I) (i : I) :
    (copy f old l).value.data i =
      if i ∈ l then (f i).value else old i := by
  induction l with
  | nil => simp [copy]
  | cons j l ih =>
    by_cases h : i = j
    · subst i; simp [copy]
    simp [copy,h,ih]

omit [Fintype I] in
theorem supported (l : List I) :
    (copy f old l).value.lit = l.any (fun i => decide ((f i).value ≠ 0)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [copy,List.any_cons,ih]

omit [Fintype I] in
theorem copy_le (l : List I) (h : ∀ i, (f i).events.length ≤ 6) :
    (copy f old l).events.length ≤ 3 + l.length * 14 := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have u := h i
    rw [copy]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
