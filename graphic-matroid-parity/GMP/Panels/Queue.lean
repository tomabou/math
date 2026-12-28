import GMP.Panels.Adopted

/-!
# Iterating over the two slots at each level

The mathematical list in this file is only a description of the
order in which buffer cells are read. No list is allocated.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n i h len : ℕ} (q : Directory S)

def arrival (z : Buffer × ℕ) : Run ℕ :=
  Cost.bind (Cost.div z.2 2) fun j =>
  Cost.bind (Cost.read z.1 j (0,0)) fun p =>
  Cost.bind (Cost.mod z.2 2) fun side =>
  branch (Cost.eq side 0) (fun _ => ret p.1) (fun _ => ret p.2)

def visit (z : ℕ × Buffer × Docket S) : Run (Buffer × Docket S) :=
  Cost.bind (arrival (z.2.1,z.1)) fun x =>
  frame (adopt q) (z.2.1,z.2.2,x)

def commitSlots (z : ℕ × Buffer × Docket S) : Run (Buffer × Docket S) :=
  Cost.bind (Cost.add z.1 1) fun m =>
  Cost.bind (Cost.mul 2 m) fun count =>
  bounded (visit q) (count,z.2)

theorem arrival_expr : Expr Bit arrival := by certify_cost
theorem visit_checked : Checked Bit (visit q) := by
  certify_cost [arrival_expr,Checked.frame (W := Buffer) (adopt_checked q)]
theorem commitSlots_checked : Checked Bit (commitSlots q) := by
  certify_cost [bounded_checked (visit_checked q)]

def visits (len i : ℕ) (a : Buffer) (s : Docket S) :=
  loopFrom (fun j z => visit q (j,z)) len i (a,s)

variable {z : Positions (Fin n)} {a : Buffer} {x : Fin n} {xs : List (Fin n)}

def slots (z : Positions (Fin n)) (i : ℕ) :=
  if i%2 = 0 then (z (i/2)).1 else (z (i/2)).2

def sequenceOf (z : Positions (Fin n)) (len : ℕ) :=
  (List.range (2*(len+1))).map (slots z)

def Queued (a : Buffer) (i : ℕ) (xs : List (Fin n)) : Prop :=
  ∀ j x, xs[j]? = some x → arrival (a,i+j) = (x.val,8)

theorem Queued.head (u : Queued a i (x::xs)) : arrival (a,i) = (x.val,8) := u 0 _ rfl

theorem Queued.tail (u : Queued a i (x::xs)) : Queued a (i+1) xs := by
  intro j y hy
  rw [show i+1+j = i+(j+1) by omega]
  exact u (j+1) _ hy

theorem Holds.arrival (ok : Holds a z h) (bound : i < 2*(h+1)) :
    Commit.arrival (a,i) = ((slots z i).val,8) := by
  have e := ok (i/2) (by omega)
  by_cases even : i%2 = 0 <;>
    simp [Commit.arrival,Cost.bind,Cost.div,Cost.read,Cost.mod,Cost.eq,branch,ret,e,slots,both,even]

theorem Holds.queued (ok : Holds a z h) : Queued a 0 (sequenceOf z h) := by
  intro j x e
  have le := (List.getElem?_eq_some_iff.mp e).choose
  simp only [sequenceOf,List.length_map,List.length_range] at le
  have eq : slots z j = x := by
    simpa only [sequenceOf,List.getElem?_map,List.getElem?_range,le,ite_true,
      Option.map_some,Option.some.injEq] using e
  rw [Nat.zero_add,← eq]
  exact ok.arrival le

theorem visits_step (s : Docket S) (len : ℕ) (read : arrival (a,i) = (x.val,8)) :
    let u := adopt q (s,x.val)
    let t := visits q len (i+1) a u.1
    visits q (len+1) i a s = (t.1,u.2+11+t.2) := by
  simp only [visits,loopFrom,visit,Cost.bind,read,frame,Prod.mk.injEq,true_and]
  omega

theorem commitSlots_eq (s : Docket S) (a : Buffer) (h : ℕ) :
    let t := visits q (2*(h+1)) 0 a s
    commitSlots q (h,a,s) = (t.1,t.2+4) := by
  simp only [commitSlots,Cost.bind,Cost.add,Cost.mul,visits,bounded,Cost.loop,Prod.mk.injEq,true_and]
  omega

end GMP.Panels.Commit
