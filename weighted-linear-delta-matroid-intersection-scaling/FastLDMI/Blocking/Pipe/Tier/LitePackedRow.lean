import FastLDMI.Blocking.Pipe.Tier.LiteMasks

/-! A recovered layer is read deterministically by the packet grammar and carries both mask and fork certificates. -/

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
def WellRead (w : Zone I X K) (Z : Finset I) (z : Slip I X K)
    (rs ys : List (Reply I K)) :=
  ∃ ps, Reading z.2 rs ps ∧ GoodLayer w Z z ps ∧
    ys = fill z.1 (readPackets w ps).2

theorem packed_row (b : Stage w rq)
    (pre : Prefix w.matrix w.sources Z₀ w.live)
    (g : Seeded w.matrix w.sources w.live w.plan cap μ)
    (wires : Wiring w.plan w.T μ (serialBudget cap) w.ports)
    (v : SoundSink w.matrix w.sources (w.live \ w.H) ln.sink)
    (f : Covered w.plan.base w.T U R₀)
    (z : Memo.Shipment w.matrix w.sources w.live U w.plan μ w.ports width ln
      result R₀ win rs₀ ans₀)
    (h : 2 * U.card + width ≤ cap)
    (l : Roll lower ans₀.final.tape.child.log win strip)
    (ans : Ribbon ln.sink ln.first ans₀.final.tape.child out₀) :
    ∃ r out₁, Roll (launch b μ lower) result.log win r ∧ Short b μ lower r ∧
      (portion b μ lower r).2 = strip ∧
      WellRead w Z₀ (portion b μ lower r).1 out₀ out₁ ∧
      Ribbon (ln.push w.matrix w.sources w.live w.plan μ w.ports).sink
        (ln.push w.matrix w.sources w.live w.plan μ w.ports).first result out₁ := by
  obtain ⟨ps,a,t,k,j⟩ := queue_result (A:=w.matrix) (c:=w.plan)
    (b:=startAt w.plan w.matrix w.sources w.live ln μ)
    (sink:=ln.sink) ⟨g.scheme,fun _ _ m => m⟩ z.ran (f.mono z.charged) w.flag
  obtain ⟨_,_,_,_,_,req,d,y⟩ := j.rows rfl z.ended
  have c := unpack_scan (d:=ln) (c:=w.plan) (p:=w.ports) (μ:=μ)
    (A:=w.matrix) (S:=w.sources) (L:=w.live)
    (u:=(ln.push w.matrix w.sources w.live w.plan μ w.ports).first) (v:=result) z.trace
  obtain ⟨r,u,e,q,p,m,bound⟩ := recovered b μ g.scheme g.order c req d l
  have t' : readPackets w ps =
      (bookState ans₀.final,rs₀.map Arrival.reply) := t
  refine ⟨r,_,u,e,q,⟨ps,⟨a,(m.trans y).symm,k.unique v.unique ans⟩,
    ⟨pre,g.palette,g.order,bound,?_⟩,?_⟩,shipment_answers g wires v z h⟩
  · rw [t']
    exact masks g v z h
  rw [p,t']

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

