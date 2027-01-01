import FastLDMI.Hunt.Rename

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

def other (a : Option V) (i : V) := Pulse.cases a (fun _ => ref i) (fun j => ref j)

@[simp] theorem other_val (a : Option V) (i : V) : (other a i).val = a.getD i := by
  cases a <;> rfl
theorem other_time (a : Option V) (i : V) : (other a i).time = 4 := by
  cases a <;> rfl

def up (d : Axis V) (l : List V) (t : State V K) (i : V) := do
  let a ← parent t i
  let j ← other a i
  merge d l t i j

def resolve (d : Axis V) (l : List V) (t : State V K) (i : V) (a : Option V) := do
  let j ← other a i
  let r ← rank t a
  let p ← born t i
  let q ← born t j
  let x ← lt r p
  let y ← lt q p
  let z ← lt p q
  test x (fun _ => up d l t i) fun _ =>
    test y (fun _ => up d l t i) fun _ =>
      test z (fun _ => up d l t j) (fun _ => merge d l t j i)

theorem up_val (d : Axis V) (o : Order C l) (u : Local t C) (p : t.active i) :
    (up d l t i).val = t.up i := by
  simp only [up,bind_val,parent_val,other_val,merge_val d o u p,State.up]

theorem up_le (d : Axis V) (l : List V) (t : State V K) (i : V) :
    (up d l t i).time ≤ 66*(l.length+1) := by
  simp only [up,bind_time,other_time,parent_time]
  have := merge_le d l t i (other (parent t i).val i).val; omega

theorem resolve_val (d : Axis V) (o : Order C l) (u : Local t C)
    (p : t.active i) (q : t.active (a.getD i)) :
    (resolve d l t i a).val = t.resolve i a := by
  simp only [resolve,bind_val,other_val,rank_val,born_val,lt,test_val,decide_eq_true_eq,
    up_val d o u p,up_val d o u q,merge_val d o u q,State.resolve]

theorem resolve_le (d : Axis V) (l : List V) (t : State V K) (i : V) (a : Option V) :
    (resolve d l t i a).time ≤ 160*(l.length+1) := by
  simp only [resolve,bind_time,other_time,other_val,lt,test_time]
  have := born_le t i
  have := born_le t (a.getD i)
  have := rank_le t a
  have := up_le d l t i
  have := up_le d l t (a.getD i)
  have := merge_le d l t (a.getD i) i
  split_ifs <;> omega

theorem local_of_view (u : Local s C) (w : View s t) : Local t C := by
  intro i p; rw [← w.mode]; exact u i p

theorem active_of_view (x : s.active i) (w : View s t) : t.active i := by
  rw [State.active,← w.mode]; exact x

theorem resolve_exact (d : Axis V) (o : Order C l) (v : s.Valid M)
    (u : Local s C) (w : View s t) (x : s.waits D i) (g : s.earliest D i a) :
    (resolve d l t i a).val = t.resolve i a := by
  refine resolve_val d o (local_of_view u w) (active_of_view x.active w) (active_of_view ?_ w)
  cases a with
  | none => exact x.active
  | some j => exact (v.eligible (i:=j) g.1.1).active

theorem stamp_resolve (s : State V K) (i : V) (a : Option V) :
    (s.resolve i a).stamp = s.stamp := by
  simp only [State.resolve]; split_ifs <;> rfl


end
end FastLDMI.Hunt.Code
