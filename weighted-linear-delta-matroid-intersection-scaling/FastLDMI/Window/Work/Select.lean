import FastLDMI.Window.Work.Merge

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Desk
variable {d : Desk V K} {g : V → Option (Option V)} {m : V → V}

def select (d : Desk V K) (m : V → V) (i : V) (a : Option V) :=
  let j := a.getD i
  if d.rank a < d.born m i then (i,(d.first m i).getD i)
  else if d.born m j < d.born m i then (i,(d.first m i).getD i)
  else if d.born m i < d.born m j then (j,(d.first m j).getD j)
  else (j,i)

def resolve (d : Desk V K) (m : V → V) (v : Index V) (i : V) (a : Option V) :=
  let j := d.select m i a
  let y := d.merge m v j.1 j.2
  (⟨y.value,y.cost + steps [
    .read,.read,.jump,.read,.write,.read,.read,.jump,.read,.read,.jump,.read,.write,
    .read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.write,
    .read,.jump,.read,.read,.jump,.read,.write,.read,.read,.jump,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.write,
    .read,.jump,.read,.read,.jump,.read,.write,.read,.read,.jump,.read,.jump,
    .read,.read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.write,.write,.read,.read,
    .read,.read,.read,.jump,.read,.write]⟩ : Result (Desk V K))

def Collapse (s t : State V K) (i j : V) :=
  t = s.merge i j ∧ s.active i ∧ s.active j ∧ s.tag i ≠ s.tag j

omit [Fintype V] [Field K] [DecidableEq V] in
theorem lower_bound (z : s.known a) : 1 ≤ s.rank a := z

theorem collapseUp (v : s.Valid M) (x : s.active i) (z : 1 < s.born i) :
    Collapse s (s.up i) i ((s.parent i).getD i) := by
  have r := v.prev x
  have h := v.prev_out x
  refine ⟨rfl,x,?_⟩
  rw [State.born] at z
  cases e : s.parent i with
  | none => rw [e] at z; exact (lt_irrefl 1 z).elim
  | some j =>
    rw [e] at r h
    exact ⟨(v.eligible r).active,Ne.symm h⟩

theorem Plays.choice (u : d.Plays D s R p) (v : s.Valid M) (x : s.waits D i)
    (b : s.earliest D i a) :
    Collapse s (s.resolve i a) (d.select D.hub i a).1 (d.select D.hub i a).2 := by
  simp only [Desk.select,State.resolve,u.rank,u.born x.active,u.first x.active]
  by_cases h : s.rank a < s.born i
  · rw [if_pos h,if_pos h]
    exact collapseUp v x.active (lt_of_le_of_lt (lower_bound b.1.1) h)
  rw [if_neg h,if_neg h]
  obtain ⟨j,rfl,_⟩ := v.inside x.2 b (le_of_not_gt h)
  have r := (v.eligible (i := j) b.1.1).active
  simp only [Option.getD_some,u.born r,u.first r]
  split
  · rename_i t
    exact collapseUp v x.active (lt_of_le_of_lt (lower_bound (v.prev r)) t)
  split
  · rename_i t
    exact collapseUp v r (lt_of_le_of_lt (lower_bound (v.prev x.active)) t)
  exact ⟨rfl,r,x.active,b.1.2.1⟩

theorem Plays.resolve (u : d.Plays D s R p) (z : s.Valid M) (v : Index V)
    (x : s.waits D i) (b : s.earliest D i a) :
    (d.resolve D.hub v i a).value.Plays D (s.resolve i a) R p ∧
    (d.resolve D.hub v i a).cost ≤ 23*v.len+150 := by
  have e := u.choice z x b
  obtain ⟨r,t⟩ := u.merge (i := (d.select D.hub i a).1) z v e.2.2.1
  rw [← e.1] at r
  refine ⟨r,?_⟩
  simp only [Desk.resolve,steps,List.length_cons,List.length_nil]
  omega

end Desk

end
end FastLDMI.Gliding
