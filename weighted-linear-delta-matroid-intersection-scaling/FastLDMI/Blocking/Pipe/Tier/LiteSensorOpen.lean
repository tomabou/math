import FastLDMI.Blocking.Pipe.Tier.LiteSensorCPU

/-! Match notification and initial fork or leaf to the logical driver. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {h₀ : ContextA I K} {s₀ : Front I X K} {tk : Chit I X K}
local notation "Pk" => Packet I X K
local notation "Sh" => Shipment I X K
local notation "Fr" => Front I X K

namespace Sensor
variable {z : Registry q} {z₀ : Registry rq} {r₀ : Sensor rq I K}
local notation "Send" => Output I Sh (Sensor q I K)
local notation "SendW" => Output I Sh (Sensor rq I K)

def ViewStep (w : Zone I X K) (q : Room w.plan.slot) (z : Registry q)
    (s : Front I X K) :=
  Step (device w q) id (Coupled w q) (encode w.H z s) (front w s)

theorem notify_ok (g : Scheme w.T w.H φ w.matrix) (z : Registry rq) (j : Pk) :
    ViewStep w rq z (.notify φ z.key j) := by
  rw [ViewStep,front,cart,inspect]
  by_cases e : z.key j.a = z.key j.b
  · rw [if_pos e,Step]
    refine ⟨encode w.H z (.idle φ z.key),?_,coupled (w:=w) g rfl⟩
    simp only [device,encode,process,notify,if_pos e];rfl
  · rw [if_neg e,Step]
    let r := z.combine j.a j.b
    refine ⟨encode w.H r.value (.root φ (fuse z.key j.a j.b) j.x j.y),
      ?_,coupled (w:=w) g (z.combine_ok j.a j.b).1⟩
    simp only [device,encode,process,notify,if_neg e,(Page.load_ok ..).1];rfl

theorem root_ok (g : Scheme w.T w.H φ w.matrix) (z : Registry rq) (x y : I → K) :
    ViewStep w rq z (.root φ z.key x y) := by
  have p := (clipped w.H x).probe (o:=w.plan.row) (clipped w.H y)
  rw [ViewStep,front,cart,inspect]
  cases e : probe w.plan.row w.plan.H x y with
  | none =>
    rw [Step]
    refine ⟨encode w.H z (.back φ z.key ∅ .stop),?_,coupled (w:=w) ⟨g,.empty,trivial⟩ rfl⟩
    simp only [device,encode,process,root,rankProbe_ok,p,show probe w.plan.row w.H x y = _ from e,Tag.empty_ok,enclose];rfl
  | some k =>
    rw [Step]
    have n := probe_here e
    refine ⟨encode w.H z (.look φ z.key (Lane.start w.T φ x y k) (.root x y k)),
      ?_,coupled (w:=w) ⟨g,.start ..,n⟩ rfl⟩
    simp only [device,encode,process,root,rankProbe_ok,p,show probe w.plan.row w.H x y = _ from e,enclose,localResidue_ok n,
      Mini.enter_ok g n,alert,ink,toll,visible n]
    rfl

end Sensor

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

