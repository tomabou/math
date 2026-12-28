import GMP.Time.Search.Locate

/-!
# Retrieving the two exits and trimming the stacks

Each trimmed stack starts at the corresponding scanned vertex, and its
last entry, if present, is the entrance immediately after the joint.
The two stacks are reusable at the next epoch.
-/

namespace GMP.Search.Climb

open GMP.Cost GMP.Graphic UMP.HI Ordered.Input Names Track

abbrev Workspace := ℕ × Track × Track
abbrev Report := ℕ × Stamp × Stamp
abbrev Found := Report × Guide × Workspace

namespace Workspace

abbrev epoch (a : Workspace) := a.1
abbrev high (a : Workspace) := a.2.1
abbrev low (a : Workspace) := a.2.2

structure Ready (a : Workspace) (N : ℕ) : Prop where
  left : a.high.Ready N a.epoch
  right : a.low.Ready N a.epoch

def reserve (N : ℕ) : Run Workspace :=
  Cost.bind (Track.allocate N) fun p =>
  Cost.bind (Track.allocate N) fun r =>
  ret (1,p,r)

theorem reserve_checked : Checked Bit reserve := by certify_cost [Track.allocate_checked]

theorem reserve_cost (N : ℕ) : (reserve N).2 = 10 + 12*N := by
  simp only [reserve,bind_cost,allocate_cost,ret]
  omega

theorem reserve_ready (N : ℕ) : Ready (reserve N).1 N :=
  ⟨allocate_ready _,allocate_ready _⟩

end Workspace

namespace Found

abbrev joint (a : Found) := a.1.1
abbrev left (a : Found) := a.1.2.1.2.2
abbrev right (a : Found) := a.1.2.2.2.2
abbrev highSize (a : Found) := a.1.2.1.2.1
abbrev lowSize (a : Found) := a.1.2.2.2.1
abbrev guide (a : Found) := a.2.1
abbrev work (a : Found) := a.2.2

def trim (z : Jump) : Run Found :=
  Cost.bind (Cost.read z.left.marks z.joint blank) fun a =>
  Cost.bind (Cost.read z.right.marks z.joint blank) fun b =>
  Cost.bind (Cost.add z.epoch 1) fun i =>
  ret ((z.joint,a,b),z.guide,i,z.left,z.right)

theorem trim_checked : Checked Bit trim := by certify_cost

def find (v : (ℕ × ℕ) × Guide × Workspace) : Run Found :=
  Cost.bind (Jump.first ((v.2.2.epoch,v.1.1,v.1.2),v.2.1,v.2.2.2)) trim

theorem find_checked : Checked Bit find := by certify_cost [Jump.first_checked,trim_checked]

variable {n m : ℕ} {s : State (Node n m) Bit} {x y : Node n m} {f : Fork (Node n m)}
  {a : Found} {q : Guide} {w : Workspace} {e : ℕ}

structure Matches (a : Found) (q : Guide) (s : State (Node n m) Bit)
    (f : Fork (Node n m)) : Prop where
  keep : a.guide = q
  ready : a.work.Ready (Tree.capacity n m)
  center : a.joint = common s f
  high : a.left = num f.left
  low : a.right = num f.right
  highLen : a.highSize = steps s f.high
  lowLen : a.lowSize = steps s f.low
  highStack : ∀ i < steps s f.high,
    (pending s f.high)[i]?.map num = some (a.work.high.entry i)
  lowStack : ∀ i < steps s f.low,
    (pending s f.low)[i]?.map num = some (a.work.low.entry i)

theorem trim_val (z : Jump) : (trim z).1 =
    ((z.joint,z.left.mark z.joint,z.right.mark z.joint),z.guide,z.epoch+1,z.left,z.right) := rfl

theorem trim_spec (z : Jump) (t : Meet s x y f) (d : Jump.Done s x y f q e z) :
    Matches (trim z).1 q s f := by
  have hl : steps s f.high < Meet.time s f + 1 := Nat.lt_succ_of_le (le_max_left ..)
  have hr : steps s f.low < Meet.time s f + 1 := Nat.lt_succ_of_le (le_max_right ..)
  rw [trim_val,d.hit,d.date,t.left_stamp d.high hl,t.right_stamp d.low hr]
  refine ⟨d.saved,⟨d.high.ready,d.low.ready⟩,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i hi
    rw [t.left.stack _ hi,Option.map_some,d.high.stack i (hi.trans hl)]
  · intro i hi
    rw [t.right.stack _ hi,Option.map_some,d.low.stack i (hi.trans hr)]

theorem find_spec (t : Meet s x y f) (h : q.Models s)
    (a : w.Ready (Tree.capacity n m)) :
    Matches (find ((num x,num y),q,w)).1 q s f ∧
    (find ((num x,num y),q,w)).2 ≤ 59 + 49 * (steps s f.high + steps s f.low) := by
  obtain ⟨d,cost⟩ := Jump.first_spec t h a.left a.right
  constructor
  · exact trim_spec _ t d
  · have c (z : Jump) : (trim z).2 = 6 := rfl
    rw [find,bind_cost,c]
    change (Jump.first ((w.epoch,num x,num y),q,w.high,w.low)).2 + 6 + 1 ≤ _
    unfold Meet.time at cost
    omega

end Found
end GMP.Search.Climb
