import FastLDMI.Audit.MarkedTrace.Bind

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable {c : Marked.Controller T I K}

/-- Only the selected program is requested. -/
def select (x : Bool) {f g : Unit → Pulse A}
    (yes : ∀ a, Report c (f a)) (no : ∀ b, Report c (g b)) :
    Report c (Pulse.test x f g) :=
  let w := if x then (yes ()).run else (no ()).run
  ⟨⟨w.value,basic [.load,.branch] ++ w.path⟩,by
    cases x
    · refine ⟨(no ()).ok.1,?_⟩
      simp [w,units_append,units_basic,(no ()).ok.2,Pulse.test_time]
    · refine ⟨(yes ()).ok.1,?_⟩
      simp [w,units_append,units_basic,(yes ()).ok.2,Pulse.test_time]⟩

def answer (p : Option A) {f : Unit → Pulse B} {g : A → Pulse B}
    (miss : ∀ u, Report c (f u)) (hit : ∀ a, Report c (g a)) :
    Report c (Pulse.cases p f g) :=
  let w := match p with
    | none => (miss ()).run
    | some x => (hit x).run
  ⟨⟨w.value,basic [.tag,.branch,.load] ++ w.path⟩,by
    cases p with
    | none =>
      refine ⟨(miss ()).ok.1,?_⟩
      simp [w,units_append,units_basic,(miss ()).ok.2,Pulse.cases]
    | some x =>
      refine ⟨(hit x).ok.1,?_⟩
      simp [w,units_append,units_basic,(hit x).ok.2,Pulse.cases]⟩

end
end FastLDMI.Audit.MarkedTrace
