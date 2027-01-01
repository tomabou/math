import FastLDMI.Audit.MarkedTrace.Weights
import FastLDMI.Forward.Chart

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

def keep (v : Axis T) (U t : Finset T) : Replay (Forward.keep v U t) :=
  mask v fun i =>
    link (bit t i) fun b =>
    test b (fun _ => literal false) (fun _ => bit U i)

def price (v : Axis T) (t : Finset T) (p : T → ℤ) : Replay (Forward.price v t p) :=
  tab v fun i =>
    link (bit t i) fun b =>
    test b (fun _ => literal 0) (fun _ => read p i)

/-- The only offset used in this handler is the literal 4. -/
def transfer (v : Axis I) (d : Finset I) (f : I → ℤ) : Replay (Forward.transfer v d f 4) :=
  tab v fun i =>
    link (read f i) fun e =>
    link (bit d i) fun b =>
    test b (fun _ => sub 4 e) (fun _ => reference e)

def update (v : Axis T) (w : Axis I) (S : Chart T I K) (L : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) : Replay (Forward.update v w S L t d 4) :=
  link (reference S.live) fun U =>
  link (reference S.price) fun P =>
  link (reference S.fee) fun F =>
  link (keep v U t) fun b =>
  link (price v t P) fun p =>
  link (transfer w d F) fun f =>
  reference (Chart.mk L b f p)

def selectedAxis (t : Finset T) (d : Finset I) (i : Axes T I) :
    Replay (Forward.selectedAxis t d i) :=
  view i (bit t) fun j => view j (bit d) (bit d)

def selectedAxes (v : Axis (Axes T I)) (t : Finset T) (d : Finset I) :
    Replay (Forward.selectedAxes v t d) :=
  mask v (selectedAxis t d)

def delta (b : Axis I) (l r : Finset I) : Replay (Tier.Install.delta b l r) :=
  mask b fun i =>
    link (bit l i) fun x =>
    link (bit r i) fun y =>
    differ x y

end
end FastLDMI.Audit.MarkedTrace
