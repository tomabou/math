import GMP.Queries.Tracks.Column

/-!
# Issuing the changes in the old order

In the short regime only the current list of changed edges has
to be retained. For each opening two marks per changed edge are
read from that list. The two dates need no separate scan.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}

open GMP.Reduction.ArrayCode (load)

variable {l l' : Ledger G} {ids : Array ℕ}

def token (z : ℕ × Array ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.div z.2.2 2) fun i =>
  Cost.bind (Cost.read z.2.1 i 0) fun k =>
  Cost.bind (Cost.sub k 1) fun e =>
  Cost.bind (Cost.mul 2 e) fun a =>
  Cost.bind (Cost.add z.1 a) fun t =>
  Cost.bind (Cost.mod z.2.2 2) fun j =>
  Cost.add t j

def which (n : ℕ) (ids : Array ℕ) (j : ℕ) :=
  n+1+2*edited ids (j/2)+j%2

theorem token_expr : Expr Bit token := by certify_cost
theorem token_eq (n : ℕ) (ids : Array ℕ) (j : ℕ) :
    token (n+1,ids,j) = (which n ids j,13) := rfl

theorem which_eq (n j : ℕ) (ids : Array ℕ) (b : Bool) :
    which n ids (2*j+b.toNat) = arc (n+1) (edited ids j) b := by
  have := show b.toNat ≤ 1 by cases b <;> decide
  unfold which arc
  rw [show (2*j+b.toNat)/2 = j by omega,show (2*j+b.toNat)%2 = b.toNat by omega]

abbrev Memory (E : Type) := (Array ℕ × E) × Data

def mark (z : Memory E × CutAt) :=
  Cost.bind (token (z.1.2.1.2.1,z.1.1.1,z.2.2.2.2)) fun x =>
  Cost.bind (frame point (z.1.1,z.1.2,z.2.1,x)) fun v =>
  Cost.bind (Cost.add v.2.2 1) fun j => ret ((v.1,v.2.1),j)

theorem mark_checked : Checked Bit (mark (E := E)) := by
  unfold mark
  certify_cost [token_expr,point_checked]

def threshold (l : Ledger G) (ids : Array ℕ) (i j : ℕ) :=
  rank (room n m) (l.pos i) (which n ids j)+1

theorem mark_spec (h : l.Sees Q bits D) (hi : i ≤ l.time) (ids : Array ℕ) (y : E)
    (t c j : ℕ) :
    Port.result (mark (((ids,y),D),i,t,c,j)) ((ids,y),D)
      (threshold l ids i j) (travelCost bits+22) := by
  obtain ⟨_,_,_,lt,snap,eq⟩ := h
  have ok := point_spec snap (hi.trans lt) (which n ids j)
  rw [eq _ hi] at ok
  have V : D.1.2.1 = n+1 := congrArg Prod.fst snap.header
  simp only [Port.result,mark,V,token_eq,Cost.bind,Cost.add,frame,ok.1,ret,threshold]
  have := ok.2
  exact ⟨trivial,by omega⟩

theorem more {C x k : ℕ} (z : l.Goes l' ids) (hi : i ≤ l.time) (few : 2*ids.size ≤ k)
    (a : changes C l' i c x) :
    changes C l i c x ∨ c < C ∧ ∃ j < k, threshold l ids i j = x := by
  unfold changes at a
  rw [z.pos _ hi,z.tree _ hi] at a
  rcases newly_swapped z.changes a with old|⟨hc,j,hj,b,rfl⟩
  · exact .inl old
  have := show b.toNat ≤ 1 by cases b <;> decide
  refine .inr ⟨hc,2*j+b.toNat,by omega,?_⟩
  have id := z.changes.valid _ hj
  have fit : edited ids j < 2*m+n := by unfold edited; omega
  rw [threshold,which_eq,rank,room,ite_eq_left (arc_lt (n+1) fit b)]

end GMP.Queries.Tracks
