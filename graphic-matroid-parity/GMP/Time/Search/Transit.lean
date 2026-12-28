import GMP.Time.Search.Glide
import GMP.Time.Search.Stepped

/-!
# Sequential generation of the four routes

A single clock advances along all four routes. Division and
remainder distinguish the mark number and its current layer.
Only internal sites have an enabled record.
-/

namespace GMP.Search.Geometry.Flight

open GMP.Cost GMP.Cluster GMP.Queries.Digit GMP.Structures.Generation

abbrev Bound := ℕ × ℕ × ℕ × ℕ
abbrev Env := Bound × Signed
abbrev Cursor := Env × Store × ℕ

def course (s : Store) (N K d r : ℕ) (w : Signed) (t : ℕ) :=
  path s N K d w (t/r) (t%r)

def cursor (s : Store) (N K d r : ℕ) (w : Signed) (t : ℕ) : Cursor :=
  (((N,K,d,r),w),s,position s K d (track s w (t/r)) (t%r))

def advance (x : Cursor × ℕ) : Run (Cursor × Row) :=
  let E := x.1.1
  let b := E.1
  let s := x.1.2.1
  let i := x.1.2.2
  Cost.bind (Cost.div x.2 b.2.2.2) fun k =>
  Cost.bind (Cost.add x.2 1) fun t =>
  Cost.bind (Cost.mod t b.2.2.2) fun j =>
  Cost.bind (Cost.frame glide ((E,j),((b.1,k),E.2),s,b.2.2.1,i)) fun y =>
  Cost.bind (Cost.branch (Cost.eq y.1.2 0) (fun _ => ret y.1.1.1.2.1)
    (fun _ => ret y.2.1.2.2.2)) fun n =>
  ret ((y.1.1,y.2.1.2.1,n),y.2.2)

def itinerary := fill advance blank

theorem advance_checked : Checked Bit advance := by
  unfold advance
  certify_cost [glide_checked]

theorem itinerary_checked : Checked Bit itinerary :=
  fill_checked row_scalar advance_checked _

theorem next_layer {r : ℕ} (hr : 0 < r) (t : ℕ) :
    (t+1)%r = 0 ∨ ((t+1)/r = t/r ∧ (t+1)%r = t%r+1) := by
  have h := Nat.mod_lt t hr
  have eq := Nat.div_add_mod t r
  rcases lt_or_eq_of_le (show t%r+1 ≤ r from h) with before|last
  · right
    have a := Indexing.Codec.pop_push (q := t/r) (show t%r+1 < r from before)
    rwa [← add_assoc,eq] at a
  left
  have q := Indexing.Codec.pop_push (q := t/r+1) hr
  rw [show r*(t/r+1)+0=t+1 by rw [Nat.mul_add,mul_one]; omega] at q
  exact q.2

variable {s : Store} {N K H d i j e f h k r : ℕ} {p : Ink} {w : Signed}
    (L : Layout s N K H) (g : Incidence s N)
include L g

theorem advance_spec (hw : legal N w) (hr : 0 < r) (d t : ℕ) :
    let z := advance (cursor s N K d r w t,t)
    z.1 = (cursor s N K d r w (t+1),course s N K d r w t) ∧ z.2 ≤ 4312+280*d := by
  obtain ⟨ok,price⟩ := glide_spec L g hw
    (bound L d (track s w (t/r)) (t%r)) _ d (contains L (track_valid g hw _) d _)
  simp only [advance,cursor,Cost.bind,Cost.frame,ret,branch,Cost.div,Cost.add,Cost.mod,Cost.eq,
    ok,course,path]
  rcases next_layer hr t with reset|⟨q,v⟩
  · simp only [reset,decide_true,ite_true,position]
    exact ⟨trivial,by omega⟩
  simp only [v,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,ite_false,q,position]
  exact ⟨trivial,by omega⟩

theorem itinerary_spec (hw : legal N w) (d r : ℕ) (hr : 0 < r) :
    let z := itinerary (4*r,(((N,K,d,r),w),s,K))
    z.1.1.2.1 = s ∧ Reads z.1.2 (4*r) (course s N K d r w) ∧
      z.2 ≤ 3+4*r*(4319+280*d) := by
  have a : Tables.Stepped advance (cursor s N K d r w) (4*r)
      (course s N K d r w) (4312+280*d) := fun t _ => advance_spec L g hw hr d t
  obtain ⟨eq,ok,price⟩ := a.spec blank
  have startEq : cursor s N K d r w 0 = (((N,K,d,r),w),s,K) := by simp [cursor,position]
  rw [startEq] at eq ok price
  rw [show 4312+280*d+7 = 4319+280*d by omega] at price
  exact ⟨congrArg (fun x : Cursor => x.2.1) eq,ok,price⟩

end GMP.Search.Geometry.Flight

