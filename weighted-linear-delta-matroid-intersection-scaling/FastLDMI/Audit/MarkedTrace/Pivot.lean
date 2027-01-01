import FastLDMI.Audit.MarkedTrace.Execute
import FastLDMI.Audit.MarkedTrace.Packet

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

def pivot (L : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    Report c (Marked.pivot c.axes c.kernel L t d) :=
  after (selectedAxes c.axes t d) fun p =>
  after (reference (Matrix.of L)) fun X =>
  invoke c (.pivot X p)

/-- Both partial applications in the source share the caller's
live arguments L,t,d. They only select the two static entry points.
Their bodies run exactly when called inside execute. -/
def configured (α : I → ℤ) (x : Band T I K) (L : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) :
    Report c (do
      let f ← Pulse.ref (Marked.move c.positive L t d)
      let o ← Pulse.ref (Marked.change c.terminals c.pairs L t d)
      Marked.execute c.axes c.pairs α f o x) :=
  let z := exchangeAt c α x L t d
  ⟨⟨z.run.value,basic [.load,.store,.load,.store] ++ z.run.path⟩,z.ok.1,by
    simp only [units_append,units_basic,List.length_cons,List.length_nil,z.ok.2,
      Pulse.bind_time,Pulse.ref_val,Pulse.ref_time]
    omega⟩

def positive (α : I → ℤ) (x : Band T I K) (t : Finset T) (d : Finset I) :
    Report c (Marked.positivePivot c α x t d) :=
  after (second x) fun p =>
  after (second p) fun L =>
  chain (pivot c L t d) fun M =>
  configured c α x M t d

def exchange (α : I → ℤ) (x : Packet T I K) (t : Finset T) (d : Finset I) :
    Report c (Marked.exchange c α x t d) := by
  refine after (openBand x) ?_
  intro r
  refine after (second x) ?_
  intro e
  refine after (second e) ?_
  intro C
  refine chain (positive c α r t d) ?_
  intro y
  refine after (readTree y) ?_
  intro U
  refine chain (invoke c (.next U t d C)) ?_
  intro k
  exact localStep c (attach y k)

end
end FastLDMI.Audit.MarkedTrace
