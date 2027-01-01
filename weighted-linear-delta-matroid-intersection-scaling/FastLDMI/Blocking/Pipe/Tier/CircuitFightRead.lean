import FastLDMI.Blocking.Pipe.Tier.CircuitPlain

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

theorem fight_ok (p : Fight I X K) (h : p.valid) (v : p.strokes.length ≤ fuel.length)
    (s : List (Stroke I X K)) (rs : List (Ack I K)) :
    Takes (fight fuel (p.strokes ++ s) (p.answers ++ rs)) p p.won s rs
      (512*p.strokes.length) := by
  induction p generalizing s rs fuel with
  | same | empty =>
    cases fuel with
    | nil => simp [Fight.strokes] at v
    | cons =>
      simp only [Fight.strokes,Fight.answers,List.cons_append,List.nil_append,fight]
      exact by_give.enter.weaken (by simp)
  | proxy a b u z i j d =>
    cases fuel with
    | nil => simp [Fight.strokes] at v
    | cons _ fuel =>
      simp only [Fight.strokes,List.length_cons] at v
      simp only [Fight.strokes,Fight.answers,List.cons_append,fight,Fight.won]
      refine Takes.weaken (n:=512*d.strokes.length+64+64+128)
        (Takes.enter ?_) (by simp only [List.length_cons];omega)
      exact (hop_ok d h (fuel:=fuel) (by omega) s rs).request by_give
  | flat a b w z =>
    cases fuel with
    | nil => simp [Fight.strokes] at v
    | cons _ fuel =>
      simp only [Fight.strokes,List.length_cons] at v
      simp only [Fight.strokes,Fight.answers,List.cons_append,fight,Fight.won]
      refine Takes.weaken (n:=512*z.strokes.length+64+64+128)
        (Takes.enter ?_) (by simp only [List.length_cons];omega)
      exact (plain_ok z h (fuel:=fuel) (by omega) s rs).request by_give
  | early a b f x ih =>
    cases fuel with
    | nil => simp [Fight.strokes] at v
    | cons _ fuel =>
      simp only [Fight.strokes,List.length_cons] at v
      simp only [Fight.strokes,Fight.answers,List.cons_append,fight,Fight.won]
      refine Takes.weaken (n:=512*x.strokes.length+64+64+128)
        (Takes.enter ?_) (by simp only [List.length_cons];omega)
      refine (ih h.1 (fuel:=fuel) (by omega) s rs).request ?_
      rw [h.2,if_pos rfl]
      exact by_give
  | again a b f x y ih jh =>
    cases fuel with
    | nil => simp [Fight.strokes] at v
    | cons _ fuel =>
      simp only [Fight.strokes,List.length_append,List.length_cons] at v
      simp only [Fight.strokes,Fight.answers,List.cons_append,List.append_assoc,fight,Fight.won]
      refine Takes.weaken (n:=512*x.strokes.length+64+(512*y.strokes.length+64+64)+128)
        (Takes.enter ?_) (by simp only [List.length_append,List.length_cons];omega)
      refine (ih h.1 (fuel:=fuel) (by omega) (y.strokes++s) (y.answers++rs)).request ?_
      rw [h.2.1,if_neg (by decide)]
      refine (jh h.2.2 (fuel:=fuel) (by omega) s rs).request ?_
      exact by_give

end Parser


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
