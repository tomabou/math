import GMP.Time.Search.Bin

/-!
# Initializing singleton classes

The member array of a singleton is also a fresh reference. The
allocation loop issues exactly one such reference per name.
-/

namespace GMP.Search.Union

open GMP.Cost GMP.Graphic

def fresh (i : ℕ) : Run Cells :=
  Cost.bind (Cost.newArray ()) fun a => Cost.appendCell (a,i)

theorem fresh_checked : Checked Bit fresh := by
  have su : Scalar Bit Unit := .unit
  change Checked Bit fresh
  certify_cost [ref_create,ref_push]

def step (x : ℕ × Data) : Run Data :=
  Cost.bind (fresh x.1) fun a =>
  Cost.bind (Cost.frame Cost.appendCell ((a,x.1,x.2.2),x.2.1,x.1)) fun y =>
  Cost.bind (Cost.frame Cost.appendCell ((y.2,y.1.1,y.1.2.2.2),y.1.2.2.1,y.1.2.1)) fun z =>
  Cost.bind (Cost.frame Cost.appendCell ((z.1.1,z.2),z.1.2.2,z.1.2.1)) fun u =>
  ret (u.1.1,u.1.2,u.2)

theorem step_checked : Checked Bit step := by certify_cost [fresh_checked,ref_push,bag_push]

def setup (u : ℕ × Data) : Run Data :=
  Cost.bind (Cost.loop u.1 (fun i v => Cost.frame step (v.1,i,v.2)) u) fun v => ret v.2

theorem setup_checked : Checked Bit setup := by certify_cost [step_checked]

def create (n : ℕ) : Run Data :=
  Cost.bind (Cost.newArray ()) fun a =>
  Cost.bind (Cost.newArray ()) fun b =>
  Cost.bind (Cost.newArray ()) fun t =>
  setup (n,a,b,t)

theorem create_checked : Checked Bit create := by
  have su : Scalar Bit Unit := .unit
  change Checked Bit create
  certify_cost [ref_create,bag_create,setup_checked]

def singles (n : ℕ) : Data :=
  let a := List.range n
  (a.toArray,a.toArray,(a.map (fun i => #[i])).toArray)

theorem step_eq (n : ℕ) : step (n,singles n) = (singles (n+1),24) := by
  simp [step,Cost.bind,fresh,Cost.frame,Cost.newArray,Cost.appendCell,ret,singles,List.range_succ]
  all_goals apply Array.toList_inj.mp; simp

theorem setup_eq (m n : ℕ) :
    Cost.loop n (fun i v => Cost.frame step (v.1,i,v.2)) (m,singles 0) =
      ((m,singles n),1+26*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cost.loop_succ,ih]
    simp only [Cost.frame,step_eq,Prod.mk.injEq,true_and]
    omega

theorem create_eq (n : ℕ) : create n = (singles n,14+26*n) := by
  simp only [create,Cost.bind,Cost.newArray,setup,show ((#[],#[],#[]) : Data) = singles 0 from rfl,
    setup_eq,ret,Prod.mk.injEq,true_and]
  omega

theorem singles_rep (N i : ℕ) (hi : i < N) : (singles N).rep i = i := by
  simp [singles,Data.rep,Data.reps,elt,hi]

theorem singles_root (N i : ℕ) (hi : i < N) : (singles N).root i = i := by
  rw [Data.root,singles_rep _ _ hi]
  exact singles_rep _ _ hi

theorem singles_list (N i : ℕ) (hi : i < N) : ((singles N).bag i).toList = [i] := by
  simp [singles,Data.bag,Data.bags,items,hi]

theorem singles_valid (N : ℕ) : Valid (singles N) N := by
  constructor
  · simp [Data.reps,singles]
  · simp [Data.names,singles]
  · simp [Data.bags,singles]
  · intro i hi; rwa [singles_rep _ _ hi]
  · intro i hi; rw [singles_root _ _ hi]; exact ⟨hi,rfl⟩
  · intro i hi x; rw [singles_list _ _ hi,List.mem_singleton]
    exact ⟨fun e => by subst x; exact ⟨hi,singles_rep _ _ hi⟩,
      fun h => (singles_rep N x h.1).symm.trans h.2⟩
  · intro i hi; rw [singles_list _ _ hi]; simp

end GMP.Search.Union
