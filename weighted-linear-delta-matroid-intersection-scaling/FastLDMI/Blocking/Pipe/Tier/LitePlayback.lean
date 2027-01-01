import FastLDMI.Blocking.Pipe.Tier.LiteBottomBill

/-! Emit one strip during pull replay. Only current states are owned by the driver. The sheet serves as a proof of the run, and the stored result is the projected strip. -/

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
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}


variable {π : Ports X} {width quota : ℕ} {R₀ Z₀ : Finset I}
    {result : Journal X (Receiver X I K ln.Queue) I K}
    {ans₀ : Arrival X I K ln.Queue} {rs₀ : List (Arrival X I K ln.Queue)}
    {first last : ln.Queue} {out₀ out₁ : List (Reply I K)}
    {strip : Sheet lower.stack} {out : Ending D ln} {loads : List Census}
/-- Each action returns its operational state and its mark in one
call. No event needs to read a previous version of the name table. -/
theorem record_input (b : Stage w rq) (s : Station rq I K) (z : (Shipment I X K)) :
    let m := ((device b).controller (rated b)).read s z
    inbound b s z = ⟨(m.value,mark b (.receive s z)),m.cost⟩ := rfl

theorem record_output (b : Stage w rq) (s : Station rq I K) (e : Pulse I (Mail X I K)) :
    let m := ((device b).controller (rated b)).look s
    outbound b s = ⟨(m.value,mark b (.send s e)),m.cost⟩ := rfl

/-- Ordered buffers are appended at each transition. End-of-stage
costs expose the buffers and assemble the sequence of slips. -/
def closeBuffers (n : ℕ) := (n+1)*(localOps 21 4 18 + push1 + callWith 4) + produce 3

def writeOut (μ : List X) (g : Pilot w rq hs) (D : Type) (s : Sheet (engine μ g D).stack) :=
  MM.Result.mk (saved μ g D s)
    (Flow.scriptPrice (compiled μ g D) s + bottomPrice w μ g.body s.2.2 + closeBuffers hs.length)

def Playback (μ : List X) (g : Pilot w rq hs) (bs : List (Bid D I K)) (win : Bool)
    (r : Result (Compact I X K)) :=
  ∃ b s, Scalar.Causal (engine μ g D).stack (engine μ g D).init bs win b s ∧
    r = writeOut μ g D s

theorem Playback.unique {g : Pilot w rq hs} {r v : Result (Compact I X K)}
    (h : Playback μ g bids win r) (k : Playback μ g bids win v) : r = v := by
  obtain ⟨_,_,a,rfl⟩ := h
  obtain ⟨_,_,c,rfl⟩ := k
  rw [(a.unique c (.id ..)).2.2]

def playbackBudget (W n u : ℕ) := (u + 7*n+4)*(121000*W+500)

theorem playback_bound (g : Pilot w rq hs) (D : Type) {xs : List (Bid D I K)}
    {s : Sheet (engine μ g D).stack}
    (h : Scalar.Causal (engine μ g D).stack (engine μ g D).init xs win bill s) :
    (writeOut μ g D s).cost ≤ playbackBudget rq.term hs.length (Flow.units rq.interval bill) := by
  have a := Flow.script_allow (compiled μ g D) h
  have b := engine_bottom g h
  have d : (engine μ g D).stack.depth = 7*hs.length+3 := clock ..
  rw [d] at a
  simp only [writeOut,playbackBudget,Flow.scriptAllowance,closeBuffers,localOps,
    sourceRate,Flow.units,offload,prepareStage,askInput,sendArgs,returnArgs,test1,fetch1,store1,pair2,pass1] at a b ⊢
  ring_nf at a b ⊢
  scalar_charges

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

