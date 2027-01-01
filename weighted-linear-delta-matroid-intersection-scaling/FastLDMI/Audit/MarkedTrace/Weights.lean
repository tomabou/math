import FastLDMI.Audit.Harvest.Array
import FastLDMI.Global.Marked.Load

namespace FastLDMI.Audit.MarkedTrace
open LDMI Global Arbor Numeric Numeric.Dynamic Scaling HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

def flipSign (x : ℤ) : Replay (Pulse.intNeg x) :=
  ⟨⟨-x,[.load,.arithmetic]⟩,rfl,rfl⟩

def differ (x y : Bool) : Replay (Pulse.xor x y) :=
  ⟨⟨decide (x ≠ y),[.load,.load,.compare]⟩,rfl,rfl⟩

def signed (w : I → ℤ) (o : Finset I) (i : I) : Replay (Tier.Tiny.signed w o i) :=
  link (read w i) fun x =>
  link (bit o i) fun b =>
  test b (fun _ => flipSign x) (fun _ => reference x)

def sign (b : Axis I) (o : Finset I) (w : I → ℤ) : Replay (Marked.sign b o w) :=
  tab b (signed w o)

def weights (b : Axis I) (α : I → ℤ) (m : I → Mark) : Replay (Tier.Flux.weights b α m) :=
  tab b fun i =>
    link (read m i) fun x =>
    link (reference x.z) fun z =>
    link (read α i) fun a =>
    link (sub a z) fun u =>
    link (add u u) fun v =>
    add v v

def fresh (m : Mark) (b : Bool) : Replay (Tier.Flux.fresh m b) :=
  link (reference m.seen) fun s =>
  option s (fun _ => literal true) (fun c => differ c b)

def adjust (m : Mark) (cur : Bool) : Replay (Tier.Flux.adjust m cur) :=
  link (fresh m cur) fun f =>
  test f (fun _ =>
    link (reference m.z) fun z =>
    link (test cur (fun _ => add z 1) (fun _ => sub z 1)) fun k =>
    link (retag (some cur)) fun s =>
    reference (Mark.mk k s)) (fun _ => reference m)

def revise (b : Axis I) (m : I → Mark) (D o : Finset I) : Replay (Tier.Flux.revise b m D o) :=
  tab b fun i =>
    link (read m i) fun x =>
    link (bit D i) fun h =>
    test h (fun _ => link (bit o i) (adjust x)) (fun _ => reference x)

end
end FastLDMI.Audit.MarkedTrace
