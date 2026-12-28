import GMP.Time.Search.Combine
import GMP.Time.Table

/-!
# Physical storage of the predecessor forest

Two name tables are shared between the root walks and the union
routine. A predecessor is stored only at the logical name of a
current block, so one write suffices for a whole registration.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Directory := Guide × Union.Bags

namespace Directory

def regroup (z : Directory) : Union.Data := (z.1.rep,z.1.label,z.2)

def pack (d : Union.Data) (p : Array ℕ) : Directory := ((d.1,d.2.1,p),d.2.2)

theorem unpack (d : Union.Data) (p : Array ℕ) : regroup (pack d p) = d := rfl

def allowance (z : Directory) := Union.potential z.regroup z.1.parent.size

def identityCell (z : ℕ × ℕ) : Run ℕ := ret z.2

theorem identity_checked : Checked Bit (Cost.table identityCell 0) :=
  Cost.table_checked .index .index (.value .snd) _

def start (N : ℕ) : Run Directory :=
  Cost.bind (Union.create N) fun d =>
  Cost.bind (Cost.table identityCell 0 (0,N)) fun p =>
  ret ((d.1,d.2.1,p),d.2.2)

theorem start_checked : Checked Bit start := by certify_cost [Union.create_checked,identity_checked]

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {c : Config (Node n m)} {q : Directory} {r : Roll.Data}

structure Represents (q : Directory) (t : State (Node n m) Bit) : Prop where
  shape : Union.Valid q.regroup (Tree.capacity n m)
  size : q.1.parent.size = Tree.capacity n m
  models : q.1.Models t

theorem Represents.denotes (a : q.Represents t) : Union.Denotes q.regroup t := a.models.name_eq

theorem start_spec (c : Config (Node n m)) (M : Node n m → Node n m → Bit) :
    let N := Tree.capacity n m
    let v := start N
    v.1.Represents (c.start M) ∧ v.2 + allowance v.1 ≤ 19+33*N + 10*(N*Nat.log 2 N) := by
  intro N v
  let p := Cost.table identityCell 0 (0,N)
  obtain ⟨size,cost,get⟩ := Cost.table_spec identityCell 0 0 N
  have cp : p.2 = 3+7*N := by simp [p,cost,identityCell,ret]
  have val : v.1 = pack (Union.singles N) p.1 := by
    simp only [v,start,Cost.bind,Union.create_eq]; rfl
  have time : v.2 = 19+33*N := by
    simp only [v,start,Cost.bind,Union.create_eq,ret]
    change 14+26*N+(p.2+0+1)+1 = _
    omega
  rw [val,time]
  refine ⟨⟨Union.singles_valid _,size,?_,?_⟩,?_⟩
  · intro x
    exact Union.singles_root N _ (bound x)
  · intro x
    rw [Guide.upNum]
    have e : (pack (Union.singles N) p.1).1.block (num x) = num x :=
      Union.singles_root N _ (bound x)
    rw [e]
    change (Cost.table identityCell 0 (0,N)).1[num x]?.getD 0 = num x
    rw [get _ (bound x)]
    rfl
  apply Nat.add_le_add_left
  unfold allowance
  rw [unpack,show (pack (Union.singles N) p.1).1.parent.size = N from size]
  exact Union.potential_bound _ _

def redirect (z : (ℕ × ℕ) × Array ℕ) : Run (Array ℕ) :=
  branch (Cost.eq z.1.2 0)
    (fun _ => ret z.2)
    (fun _ => Cost.write z.2 z.1.1 z.1.2)

theorem redirect_checked : Checked Bit redirect := by certify_cost

theorem redirect_size (i j : ℕ) (p : Array ℕ) : (redirect ((i,j),p)).1.size = p.size := by
  by_cases e : j = 0 <;> simp [redirect,branch,Cost.eq,Cost.write,ret,e]

theorem redirect_cost (i j : ℕ) (p : Array ℕ) : (redirect ((i,j),p)).2 ≤ 3 := by
  by_cases e : j = 0 <;> simp [redirect,branch,Cost.eq,Cost.write,ret,e]

theorem redirect_get (i j : ℕ) (p : Array ℕ) (u : ℕ) (hu : u < p.size) :
    Union.elt (redirect ((i,j),p)).1 u =
      if u = i ∧ j ≠ 0 then j else Union.elt p u := by
  by_cases e : j = 0
  · simp [redirect,branch,Cost.eq,ret,e]
  simp [redirect,branch,Cost.eq,Cost.write,e,Union.get_write _ _ _ _ hu]

end Directory
end GMP.Search.Change
