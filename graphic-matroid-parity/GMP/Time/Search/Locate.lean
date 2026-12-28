import GMP.Time.Search.Guide

/-!
# Termination, cost and result of simultaneous climbing

The loop reserves as many iterations as the number of possible names,
plus one. Only visits through the first intersection are charged.
-/

namespace GMP.Search.Climb.Jump

open GMP.Cost GMP.Graphic UMP.HI Ordered.Input Names Track

variable {n m N : ℕ} {s : State (Node n m) Bit} {x y : Node n m} {f : Fork (Node n m)}
  {p r : Track} {q : Guide} {e i j : ℕ}

structure Done (s : State (Node n m) Bit) (x y : Node n m) (f : Fork (Node n m))
    (q : Guide) (e : ℕ) (z : Jump) : Prop where
  saved : z.guide = q
  date : z.epoch = e
  hit : z.joint = common s f
  high : Recorded s x z.left e (Meet.time s f + 1)
  low : Recorded s y z.right e (Meet.time s f + 1)

def runFrom (fuel i : ℕ) (z : Jump) := Cost.untilFrom (fun k w => tick (k,w)) fuel i z

theorem until_spec (t : Meet s x y f) (h : q.Models s) (N : ℕ)
    (fuel : ℕ) (a : Recorded s x p e i) (b : Recorded s y r e i) (j : ℕ)
    (start : i ≤ Meet.time s f) (room : Meet.time s f < i + fuel) :
    Done s x y f q e (runFrom fuel i ((N,e,j),q,p,r)).1 ∧
    (runFrom fuel i ((N,e,j),q,p,r)).2 ≤ 49 * (Meet.time s f + 1 - i) := by
  induction fuel generalizing i p r j with
  | zero => omega
  | succ fuel ih =>
    have size : i < Tree.capacity n m := start.trans_lt (by
      have lt := t.time_lt
      rwa [width,Nat.add_assoc,show 2+1 = 3 by rfl] at lt)
    have price := tick_cost h a b N j
    rw [runFrom,Cost.untilFrom,tick_val h a b t start]
    by_cases last : i = Meet.time s f
    · subst i
      simp only [decide_true,ite_true]
      exact ⟨⟨rfl,rfl,rfl,a.step size,b.step size⟩,by omega⟩
    · have recur := ih (a.step size) (b.step size) 0 (by omega) (by omega)
      simp only [last,decide_false,Bool.false_eq_true,ite_false]
      exact ⟨recur.1,by unfold runFrom at recur; omega⟩

abbrev Begin := (ℕ × ℕ × ℕ) × Guide × Track × Track

def first (w : Begin) : Run Jump :=
  Cost.bind (Cost.size w.2.2.1.stack) fun N =>
  Cost.bind (ret (((N,w.1.1,0),w.2.1,w.2.2.1.beginAt w.1.2.1,
    w.2.2.2.beginAt w.1.2.2) : Jump)) fun z =>
  Cost.repeatUntil z.1.1 (fun i v => tick (i,v)) z

theorem first_checked : Checked Bit first := by unfold first beginAt; certify_cost [tick_checked]

theorem first_spec (t : Meet s x y f) (h : q.Models s)
    (a : p.Ready (Tree.capacity n m) e) (b : r.Ready (Tree.capacity n m) e) :
    Done s x y f q e (first ((e,num x,num y),q,p,r)).1 ∧
    (first ((e,num x,num y),q,p,r)).2 ≤ 52 + 49 * Meet.time s f := by
  have cap : Meet.time s f < Tree.capacity n m := by
    have lt := t.time_lt
    rwa [width,Nat.add_assoc,show 2+1 = 3 by rfl] at lt
  have proof := until_spec t h (Tree.capacity n m) (Tree.capacity n m)
    (ready_start s x a) (ready_start s y b) 0 (Nat.zero_le _) (by omega)
  simp only [first,Cost.size,a.stackSize,bind_val,bind_cost,ret,Cost.repeatUntil]
  exact ⟨proof.1,by unfold runFrom at proof; omega⟩

end GMP.Search.Climb.Jump
