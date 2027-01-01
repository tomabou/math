import FastLDMI.Blocking.Pipe.Tier.CircuitParse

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

def hop : List (Stroke I X K) → List (Stroke I X K) → List (Ack I K) → Parse I X K (Hop I X K)
  | _::_,.descend e none::s,r::rs => enter (give (.leaf e r) r.won s rs)
  | _::fuel,.descend e (some (i,a))::s,rs =>
    enter (request (hop fuel s rs) fun x b s rs =>
      if b then give (.cut e i a x) true s rs
      else request (hop fuel s rs) fun y c t rt => give (.resume e i a x y) c t rt)
  | _,_,_ => enter bad

theorem hop_ok (p : Hop I X K) (h : p.valid) (v : p.strokes.length ≤ fuel.length)
    (s : List (Stroke I X K)) (rs : List (Ack I K)) :
    Takes (hop fuel (p.strokes ++ s) (p.answers ++ rs)) p p.won s rs (512*p.strokes.length) := by
  induction p generalizing s rs fuel with
  | leaf e r =>
    cases fuel with
    | nil => simp [Hop.strokes] at v
    | cons =>
      simp only [Hop.strokes,Hop.answers,List.cons_append,List.nil_append,hop]
      exact by_give.enter.weaken (by simp)
  | cut e i a x ih =>
    cases fuel with
    | nil => simp [Hop.strokes] at v
    | cons _ fuel =>
      simp only [Hop.strokes,List.length_cons,Nat.succ_le_succ_iff] at v
      simp only [Hop.strokes,Hop.answers,List.cons_append,hop,Hop.won]
      refine Takes.weaken (n:=512*x.strokes.length+64+64+128)
        (Takes.enter ?_) (by simp only [List.length_cons];omega)
      refine (ih h.1 v s rs).request ?_
      rw [h.2,if_pos rfl]
      exact by_give
  | resume e i a x y ih jh =>
    cases fuel with
    | nil => simp [Hop.strokes] at v
    | cons _ fuel =>
      simp only [Hop.strokes,List.length_append,List.length_cons] at v
      simp only [Hop.strokes,Hop.answers,List.cons_append,List.append_assoc,hop,Hop.won]
      refine Takes.weaken (n:=512*x.strokes.length+64+(512*y.strokes.length+64+64)+128)
        (Takes.enter ?_) (by simp only [List.length_append,List.length_cons];omega)
      refine (ih h.1 (fuel:=fuel) (by omega) (y.strokes++s) (y.answers++rs)).request ?_
      rw [h.2.1,if_neg (by decide)]
      refine (jh h.2.2 (fuel:=fuel) (by omega) s rs).request ?_
      exact by_give

end Parser


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
