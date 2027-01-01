import FastLDMI.Gate.Traces.Main
import FastLDMI.ServiceFees.Calls

/-! # Every issued view has an ordered sequence of child executions -/

open LDMI
namespace FastLDMI.Gate
open Global Global.Finder Arbor ServiceSteps
noncomputable section
set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {d : Platter.Concrete.Settings V K} {mate : V → V} {X : Store V K}
    {A : Matrix V V K} {z : V → Spoke.Cell V K} {g : ℕ}

/-- The execution relation carries only the actual primitive and child actions. -/
def assembled (d : Platter.Concrete.Settings V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) (v : Evaluation) : Prop :=
  ∃ u l, Traces.Runs d mate X A z g u l ∧ v = ⟨_,⟨u,Traces.bill d l⟩⟩

structure Built (d : Platter.Concrete.Settings V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) : Prop where
  safe : View.Safe d mate X A z g
  unique : let p := Platter.Concrete.form d mate X A z g
    ∃! l, Traces.Runs d mate X A z g p.val l ∧ (∀ x ∈ Traces.issued l, x.good d) ∧
      p.time = Traces.overhead d l + ((Traces.issued l).map Traces.Child.charge).sum
  issued : let p := Platter.Concrete.form d mate X A z g
    ∃! cs : List (Traces.Child V K),
      (∀ x ∈ cs, d.desk.process x.b x.arg x.answer x.time) ∧
      ∃ l, Traces.Runs d mate X A z g p.val l ∧ Traces.issued l = cs ∧
        p.time = Traces.overhead d l + (31*cs.length + (cs.map Traces.Child.time).sum)

theorem built (h : View.Safe d mate X A z g) : Built d mate X A z g :=
  ⟨h,Traces.trace h,Traces.call_list h⟩

theorem Built.iff (h : Built d mate X A z g) (v : Evaluation) :
    assembled d mate X A z g v ↔ v = pulseResult (Platter.Concrete.form d mate X A z g) := by
  constructor
  · rintro ⟨u,l,r,rfl⟩
    obtain ⟨a,b⟩ := (View.form_iff h.safe _ _).mp r.exec
    rw [pulseResult,a,b]
  · rintro rfl
    obtain ⟨l,⟨r,b⟩,_⟩ := (Traces.run_iff _ _).mp (View.form_run h.safe)
    exact ⟨_,l,r,by rw [b]; rfl⟩

end
end FastLDMI.Gate
