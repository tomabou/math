import FastLDMI.Blocking.Pipe.Tier.CircuitTurnRead

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800


variable {I X K Y G : Type} {m n r : ℕ}
    {a b : Bool} {s t fuel : List (Stroke I X K)} {rs rt : List (Ack I K)}
    {x : Y} {y : G} {qs : List (Turn I X K)}


namespace Parser

theorem many_ok (h : ∀ p ∈ qs, Turn.valid p)
    (v : (qs.flatMap Turn.strokes).length ≤ fuel.length) :
    Takes (many fuel (qs.flatMap Turn.strokes) (qs.flatMap Turn.answers))
      qs false [] [] (1024*(qs.flatMap Turn.strokes).length + 256) := by
  induction qs generalizing fuel with
  | nil =>
    simp only [List.flatMap_nil,many]
    exact by_give.enter.weaken (by simp)
  | cons p qs ih =>
    obtain ⟨f,t⟩ := List.forall_mem_cons.mp h
    have l := nonempty p
    simp only [List.flatMap_cons,List.length_append] at v
    cases fuel with
    | nil => simp only [List.length_nil] at v;omega
    | cons z fuel =>
      simp only [List.length_cons] at v
      rw [List.flatMap_cons,List.flatMap_cons,many_cons]
      refine Takes.weaken (n:=512*p.strokes.length+64+
        (1024*(qs.flatMap Turn.strokes).length+256+64+64)+128)
        (Takes.enter ?_) (by rw [List.length_append];omega)
      refine (turn_ok p f (fuel:=fuel) (by omega) _ _).request ?_
      exact (ih t (fuel:=fuel) (by omega)).request by_give

def decode (s : List (Stroke I X K)) (rs : List (Ack I K)) :
    Result (List (Turn I X K)) :=
  let a := many s s rs
  ⟨match a.value with | none => [] | some t => t.1,
    callWith 3 + a.cost + readNode 4 + formNode 0 + produce 1⟩

theorem decode_ok [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K] [Fintype X]
    (h : Read s rs qs) :
    (decode s rs).value = qs ∧ (decode s rs).cost ≤ 1024*(s.length+1) := by
  have a := many_ok h.valid (fuel:=s) (by rw [h.strokes])
  rw [h.strokes,h.answers] at a
  have t := a.cost
  simp only [decode,a.eq,true_and]
  scalar_charges

end Parser


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
