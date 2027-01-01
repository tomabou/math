import FastLDMI.Blocking.Pipe.Tier.CircuitFightRead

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

def turn (fuel : List (Stroke I X K)) :
    List (Stroke I X K) → List (Ack I K) → Parse I X K (Turn I X K)
  | .issue j false::s,rs => enter (give (.skip j) false s rs)
  | .issue j true::s,rs =>
    enter (request (fight fuel s rs) fun d _ s rs => give (.play j d) false s rs)
  | _,_ => enter bad

theorem turn_ok (p : Turn I X K) (h : p.valid) (v : p.strokes.length ≤ fuel.length+1)
    (s : List (Stroke I X K)) (rs : List (Ack I K)) :
    Takes (turn fuel (p.strokes ++ s) (p.answers ++ rs)) p false s rs
      (512*p.strokes.length) := by
  cases p with
  | skip =>
    simp only [Turn.strokes,Turn.answers,List.cons_append,List.nil_append,turn]
    exact by_give.enter.weaken (by simp)
  | play j d =>
    simp only [Turn.strokes,List.length_cons] at v
    simp only [Turn.strokes,Turn.answers,List.cons_append,turn]
    refine Takes.weaken (n:=512*d.strokes.length+64+64+128)
      (Takes.enter ?_) (by simp only [List.length_cons];omega)
    exact (fight_ok d h (fuel:=fuel) (by omega) s rs).request by_give

def many : List (Stroke I X K) → List (Stroke I X K) → List (Ack I K) →
    Parse I X K (List (Turn I X K))
  | _,[],rs => enter (give [] false [] rs)
  | _::fuel,u::us,rs =>
    enter (request (turn fuel (u::us) rs) fun x _ s rs =>
      request (many fuel s rs) fun xs _ t rt => give (x::xs) false t rt)
  | [],_::_,_ => enter bad

theorem many_cons (p : Turn I X K) (z : Stroke I X K) :
    many (z::fuel) (p.strokes ++ s) rs =
      enter (request (turn fuel (p.strokes ++ s) rs) fun x _ t r =>
        request (many fuel t r) fun xs _ w l => give (x::xs) false w l) := by
  cases p <;> rfl

theorem nonempty (p : Turn I X K) : 1 ≤ p.strokes.length := by
  cases p <;> simp [Turn.strokes]

end Parser


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
