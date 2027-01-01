import FastLDMI.Audit.MutableLease.Sweep

/-! # Reading the selected output after every table insertion -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
  Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Control Steps EpochAudit
noncomputable section

set_option maxHeartbeats 190000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 2300

variable {I X K D A : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {L clear : Finset I}
    {r : LocalData I K} {M : I → I → K} {hs : List (Finset I)}
    {d : Digest I X K} {doc : Dossier I X K} {rs : List (Reply I K)}
    {ps : List (PacketLog I X K)}
local notation "Packets" => List (PacketLog I X K)
local notation "Replies" => List (Reply I K)


local notation "Request" => List (Bid D I K)
local notation "Data" => List (BidEvent I X K D) × Dossier I X K
local notation "Answer" => Resolution D I K

def chooseAnswer (w : Zone I X K) (bs : Request) (data : Data) (t : Account I X K Replies) :
    Account I X K Answer :=
  let q := finishRead w bs data t.fixed
  ⟨q.value,q.cost,t.layers⟩

def ResolutionRun (r : LocalData I K) (M : I → I → K) (w : Zone I X K)
    (hs : List (Finset I)) (bs : Request) (data : Data) (q : Account I X K Answer) :=
  ∃ t, Sweep r M w w.live hs data.2 t ∧ q = chooseAnswer w bs data t

variable {bs : List (Bid D I K)} {data : List (BidEvent I X K D) × Dossier I X K}
    {p q : Account I X K (Resolution D I K)} {y : MM.Result (Resolution D I K)}

theorem finish_total (clear : Finset I) (w : Zone I X K) (bs : Request) (data : Data)
    (t : Account I X K Replies) :
    (chooseAnswer w bs data t).total clear = finishRead w bs data (t.total clear) := by
  simp only [Account.total,Account.charge,chooseAnswer,finishRead,Account.fixed]
  congr 1
  omega

theorem ResolutionRun.sound (e : clear = ∅) (h : ResolutionRun r M w hs bs data p) :
    ReplayMarks.ReadBack r M w hs bs data (p.total clear) ∧ p.Valid clear ∧
      p.layers.length = hs.length := by
  obtain ⟨t,g,rfl⟩ := h
  have a := g.sound e
  exact ⟨⟨_,a.1,finish_total ..⟩,a.2⟩

theorem ResolutionRun.unique (h : ResolutionRun r M w hs bs data p)
    (g : ResolutionRun r M w hs bs data q) : p = q := by
  obtain ⟨t,a,rfl⟩ := h
  obtain ⟨u,b,rfl⟩ := g
  rw [a.unique b]

theorem resolve (e : clear = ∅) (h : ReplayMarks.ReadBack r M w hs bs data y) :
    ∃ p, ResolutionRun r M w hs bs data p ∧ y = p.total clear := by
  obtain ⟨t,g,rfl⟩ := h
  obtain ⟨_,a,rfl⟩ := recover e g
  exact ⟨_,⟨_,a,rfl⟩,(finish_total ..).symm⟩

end
end FastLDMI.Audit.MutableLease
