import FastLDMI.Hunt.Contact

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

def pick (s : State V K) (a : Option V) (y : Option (Option V)) :=
  Pulse.cases y (fun _ => ref (some a)) (fun b => do
    let u ← rank s a
    let v ← rank s b
    let r ← lt u v
    test r (fun _ => ref (some a)) (fun _ => ref (some b)))

def consider (d : Axis V) (o : V → V → Pulse K) (f : V → K)
    (s : State V K) (i : V) (y : Option (Option V)) (a : Option V) := do
  let p ← clash d o f s i a
  test p (fun _ => pick s a y) (fun _ => ref y)

def find (d : Axis V) (o : V → V → Pulse K) (f : V → K)
    (s : State V K) (i : V) (l : List V) := do
  let z ← consider d o f s i none none
  walk (fun b j => consider d o f s i b (some j)) z l

theorem pick_val (s : State V K) (a : Option V) (y : Option (Option V)) :
    (pick s a y).val =
    match y with
    | none => some a
    | some b => if s.rank a < s.rank b then some a else some b := by
  cases y <;> simp [pick,Pulse.cases,lt,test_val]

theorem pick_le (s : State V K) (a : Option V) (y : Option (Option V)) :
    (pick s a y).time ≤ 32 := by
  cases y with
  | none => exact Nat.le_of_ble_eq_true rfl
  | some b =>
    have := rank_le s a; have := rank_le s b
    simp only [pick,Pulse.cases,bind_time,lt,test_time,ref_time,ite_self]
    omega

namespace Reads
variable (g : Reads D o)
include g
theorem consider_val (d : Axis V) (s : State V K) (i : V) (y : Option (Option V)) (a : Option V) :
    (consider d o D.c s i y a).val = s.consider D i y a := by
  simp only [consider,bind_val,test_val,pick_val,ref_val,State.consider]
  split
  · rename_i z; rw [if_pos ((g.clash_val ..).mp z)]; cases y <;> rfl
  · rename_i z; rw [if_neg (mt (g.clash_val ..).mpr z)]

theorem consider_le (d : Axis V) (f : V → K) (s : State V K)
    (i : V) (y : Option (Option V)) (a : Option V) :
    (consider d o f s i y a).time ≤ 2350 := by
  simp only [consider,bind_time,test_time,ref_time]
  have := g.clash_le d f s i a; have := pick_le s a y
  split <;> omega

theorem find_val (d : Axis V) (s : State V K) (i : V) (l : List V) :
    (find d o D.c s i l).val = lookup D s i l := by
  simp only [find,bind_val,walk_val,g.consider_val,lookup]

theorem find_le (d : Axis V) (f : V → K) (s : State V K) (i : V) (l : List V) :
    (find d o f s i l).time ≤ 2360*(l.length+1) := by
  unfold find
  refine (block (g.consider_le _ _ _ _ _ _) fun z =>
    walk_le (p:=fun b j => consider d o f s i b (some j))
      (fun _ _ => g.consider_le _ _ _ _ _ _) z l).trans ?_
  omega
end Reads

def awaken (s : State V K) (l : List V) := walk (fun z i => do
    let p ← starts s i
    test p (fun _ => ref (some i)) (fun _ => ref z)) none l

theorem awaken_le (s : State V K) (l : List V) :
    (awaken s l).time ≤ 44*(l.length+1) := by
  unfold awaken
  refine (walk_le (n:=36) ?_ _ _).trans (by omega)
  intro z i
  simp only [bind_time,test_time,ref_time,ite_self]
  have := starts_le s i; omega

theorem awaken_spec (s : State V K) (l : List V) :
    match (awaken s l).val with
    | none => ∀ i ∈ l, ¬s.starts i
    | some i => s.starts i := by
  unfold awaken
  rw [walk_val]
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,bind_val,test_val,
      ref_val] at *
    by_cases b : (starts s i).val = true
    · rw [if_pos b]; exact (starts_val s i).mp b
    · rw [if_neg b]
      have := mt (starts_val s i).mpr b
      split at ih <;> simp_all only [List.mem_append,List.mem_singleton] <;> grind only


end
end FastLDMI.Hunt.Code
