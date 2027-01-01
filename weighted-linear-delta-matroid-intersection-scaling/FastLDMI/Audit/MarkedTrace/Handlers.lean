import FastLDMI.Audit.MarkedTrace.Pivot

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable (c : Marked.Controller T I K)

def initial (X : Store (Axes T I) K) (L : Mat (Axes T I) K) :
    Report c (Marked.initial c X L) :=
  after (le c.pairs.len 0) fun b =>
  select b (fun _ => invoke c (.install X L)) (fun _ => localStep c (literal none))

def prepare (x : Global.Cache.Raw T I K) : Report c (Marked.boot c x) :=
  after (first x) fun X =>
  after (second x) fun L =>
  chain (invoke c (.basis x)) fun G =>
  chain (initial c X L) fun C =>
  localStep c (pair G C)

def installAt (x : Band T I K) : Report c (Marked.installAt c.side x) :=
  after (second x) fun e =>
  after (second e) fun L =>
  after (readTree x) fun U =>
  chain (invoke c (.install U L)) fun C =>
  localStep c (attach x C)

def observeAll (α : I → ℤ) (x : Packet T I K) : Report c (Marked.watchProgram c α x) :=
  after (openBand x) fun r =>
  chain (monitor c α r) fun y =>
  installAt c y

def handle (α : I → ℤ) (x : Packet T I K) (p : Marked.Answer T I) :
    Report c (Marked.respond c α x p) :=
  answer p
    (fun _ => localStep c (pair x 0))
    (fun z =>
      after (first z) fun t =>
      after (second z) fun u =>
      after (first u) fun d =>
      after (second u) fun g =>
      chain (exchange c α x t d) fun y =>
      localStep c (pair y g))

end
end FastLDMI.Audit.MarkedTrace
