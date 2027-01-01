import FastLDMI.Blocking.Pipe.Tier.CircuitHop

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

def plain (fuel : List (Stroke I X K)) : List (Stroke I X K) → List (Ack I K) →
    Parse I X K (Plain I X K)
  | .flat a b none::s,rs => enter (give (.stop a b) false s rs)
  | .flat a b (some (e,x,z))::s,rs =>
    enter (request (hop fuel s rs) fun d u s rs => give (.lift a b e x z d) u s rs)
  | _,_ => enter bad

theorem plain_ok (p : Plain I X K) (h : p.valid) (v : p.strokes.length ≤ fuel.length)
    (s : List (Stroke I X K)) (rs : List (Ack I K)) :
    Takes (plain fuel (p.strokes ++ s) (p.answers ++ rs)) p p.won s rs
      (512*p.strokes.length) := by
  cases p with
  | stop =>
    simp only [Plain.strokes,Plain.answers,List.cons_append,List.nil_append,plain]
    exact by_give.enter.weaken (by simp)
  | lift a b e x z d =>
    simp only [Plain.strokes,List.length_cons] at v
    simp only [Plain.strokes,Plain.answers,List.cons_append,plain,Plain.won]
    refine Takes.weaken (n:=512*d.strokes.length+64+64+128)
      (Takes.enter ?_) (by simp only [List.length_cons];omega)
    exact (hop_ok d h (fuel:=fuel) (by omega) s rs).request by_give

def fight : List (Stroke I X K) → List (Stroke I X K) → List (Ack I K) → Parse I X K (Fight I X K)
  | _::_,.beginAt a b .same::s,rs => enter (give (.same a b) false s rs)
  | _::fuel,.beginAt a b (.proxy u v i j)::s,rs =>
    enter (request (hop fuel s rs) fun d t s rs => give (.proxy a b u v i j d) t s rs)
  | _::_,.beginAt a b .clear::.empty::s,rs => enter (give (.empty a b) false s rs)
  | _::fuel,.beginAt a b .clear::.wipe w::s,rs =>
    enter (request (plain fuel s rs) fun z t s rs => give (.flat a b w z) t s rs)
  | _::fuel,.beginAt a b .clear::.split f::s,rs =>
    enter (request (fight fuel s rs) fun x t s rs =>
      if t then give (.early a b f x) true s rs
      else request (fight fuel s rs) fun y c s rs => give (.again a b f x y) c s rs)
  | _,_,_ => enter bad

end Parser


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
