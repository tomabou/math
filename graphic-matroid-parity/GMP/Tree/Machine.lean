import GMP.Tree.Storage
import GMP.Tree.Links
import GMP.Structures.Auto

/-!
# A scalar depth-first traversal

An iteration either tests one new root candidate, consumes one directed
incidence, or closes one vertex. The scan boundary, current stack head and
next preorder rank are counters. The stack itself uses the vertex cells.
-/

namespace GMP.Tree

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Counters := ℕ × ℕ × ℕ
abbrev Machine := Counters × Links × Array Node × Array Row

namespace Machine

abbrev left (z : Machine) := z.1.1
abbrev top (z : Machine) := z.1.2.1
abbrev count (z : Machine) := z.1.2.2
abbrev links (z : Machine) := z.2.1
abbrev nodes (z : Machine) := z.2.2.1
abbrev rows (z : Machine) := z.2.2.2

def enter (left v name : ℕ) (z : Machine) : Run Machine :=
  Cost.bind (Cost.add z.count 1) fun next =>
  Cost.bind (Cost.edit (((left,v,next),z.links,z.rows),z.nodes)
      v (z.count,z.top,name)) fun y =>
  ret (y.1.1,y.1.2.1,y.2,y.1.2.2)

def close (n : ℕ) (z : Machine) : Run Machine :=
  Cost.bind (Cost.read z.nodes z.top (unseen n)) fun x =>
  Cost.bind (Cost.edit (((z.left,x.2.1,z.count),z.links,z.nodes),z.rows)
      x.2.2 (true,x.1,z.count)) fun y =>
  ret (y.1.1,y.1.2.1,y.1.2.2,y.2)

def advance (j : ℕ) (z : Machine) : Run Machine :=
  Cost.bind (Cost.edit ((z.1,z.links.1,z.nodes,z.rows),z.links.2) z.top j) fun y =>
  ret (y.1.1,(y.1.2.1,y.2),y.1.2.2)

def fresh (n : ℕ) (a : Array Node) (v : ℕ) :=
  Cost.bind (Cost.read a v (unseen n)) fun x => Cost.eq x.1 n

def descend (n : ℕ) (x : Arc) (z : Machine) : Run Machine :=
  Cost.bind (advance x.2.2 z) fun y =>
  branch (fresh n y.nodes x.1)
    (fun _ => enter y.left x.1 x.2.1 y)
    (fun _ => ret y)

def candidate (n twice : ℕ) (z : Machine) : Run Machine :=
  branch (Cost.eq z.left 0) (fun _ => ret z) (fun _ =>
    Cost.bind (Cost.sub z.left 1) fun v =>
    branch (fresh n z.nodes v)
      (fun _ => Cost.bind (Cost.add twice z.left) fun j => enter v v j z)
      (fun _ => ret ((v,z.top,z.count),z.2)))

def inspect (n : ℕ) (z : Machine) : Run Machine :=
  Cost.bind (Cost.read z.links.2 z.top 0) fun j =>
  branch (Cost.eq j 0) (fun _ => close n z) (fun _ =>
    Cost.bind (Cost.read z.links.1 j (0,0,0)) fun x => descend n x z)

def step (n twice : ℕ) (z : Machine) : Run Machine :=
  branch (Cost.eq z.top n) (fun _ => candidate n twice z) (fun _ => inspect n z)

theorem enter_eq (left v name : ℕ) (z : Machine) : enter left v name z =
    (((left,v,z.count+1),z.links,
      z.nodes.setIfInBounds v (z.count,z.top,name),z.rows),4) := rfl

theorem close_eq (n : ℕ) (z : Machine) :
    let x := z.nodes[z.top]?.getD (unseen n)
    close n z = (((z.left,x.2.1,z.count),z.links,z.nodes,
      z.rows.setIfInBounds x.2.2 (true,x.1,z.count)),4) := rfl

theorem advance_eq (j : ℕ) (z : Machine) :
    advance j z = ((z.1,(z.links.1,z.links.2.setIfInBounds z.top j),z.2.2),2) := rfl

theorem fresh_eq (n : ℕ) (a : Array Node) (v : ℕ) :
    fresh n a v = (decide ((a[v]?.getD (unseen n)).1 = n),3) := rfl

end Machine
end GMP.Tree
