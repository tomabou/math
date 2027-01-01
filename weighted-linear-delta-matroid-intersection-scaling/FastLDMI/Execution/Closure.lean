import FastLDMI.Blocking.Pipe.Tier.LiteReadTape

/-!
# Report collection with an explicit terminal guard

The shorter account in the search program keeps the whole node overhead
in `closeBuffers`. This version pays per visited node. It pays the final
test of the reply list inside the recursion itself, including a call
that receives the empty list. Neither traversal reads a stored length.
-/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {rq : Room w.plan.slot}
    {hs : List (Finset I)} {L : Finset I}

namespace Hardware
open Station

def collectRepliesWithGuard (o : Arms.Dag.Order I) (S : Finset I) :
    List (Mail X I K) → Result (List (Reply I K))
  | [] => ⟨[],fetch1+test1⟩
  | m::ms =>
    let r := sourceReply o S m.y m.x
    let t := collectRepliesWithGuard o S ms
    ⟨r.value :: t.value,callWith 4+r.cost+localOps 6 1 3+push1+t.cost⟩

theorem collectRepliesWithGuard_exact (o : Arms.Dag.Order I) (S : Finset I) (l : List (Mail X I K)) :
    collectRepliesWithGuard o S l = ⟨(replies o S l).value,(replies o S l).cost+(fetch1+test1)⟩ := by
  induction l with
  | nil => rfl
  | cons m l h =>
    simp only [collectRepliesWithGuard,replies,h,Nat.add_assoc]

def gatherTape (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K) (D : Type) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    (trackWires w A D v).Reports → Result (Record I X K)
  | _,_,.last _ _,x =>
    let r := collectRepliesWithGuard (X:=X) w.plan.row w.sources x.1
    ⟨([],r.value),r.cost+(localOps 20 3 18 + push1 + callWith 4)⟩
  | _,_,.next _ v,x =>
    let z : Slip I X K := (x.1,x.2.2.2.2.1)
    let r := gatherTape w A D v x.2.2.2.2.2.2.2
    ⟨(z::r.value.1,r.value.2),r.cost+(localOps 21 4 18 + push1 + callWith 4)⟩

theorem gatherTape_exact (A : I → I → K) (D : Type) (v : TrackList w rq L hs)
    (x : (trackWires w A D v).Reports) :
    gatherTape w A D v x =
      let z := readTape w A D v x
      ⟨z.value,z.cost+(hs.length+1)*(localOps 21 4 18 + push1 + callWith 4)⟩ := by
  induction v with
  | last L u =>
    simp only [gatherTape,readTape,collectRepliesWithGuard_exact,List.length_nil,zero_add,one_mul,Nat.add_assoc]
    rfl
  | next b v h =>
    simp only [gatherTape,readTape,h,List.length_cons,Nat.succ_mul,Nat.add_assoc]

def gatherReports (A : I → I → K) (g : Pilot w rq hs) (D : Type)
    (x : (wheels A g D).Reports) : Result (Compact I X K) :=
  let z := gatherTape w A D g.body x.2.2
  ⟨⟨x.2.1,z.value.1,z.value.2⟩,z.cost+produce 3⟩

theorem gatherReports_exact (A : I → I → K) (g : Pilot w rq hs) (D : Type)
    (x : (wheels A g D).Reports) :
    gatherReports A g D x = readReports A g D x := by
  simp only [gatherReports,readReports,gatherTape_exact,closeBuffers,Nat.add_assoc]

end Hardware
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
