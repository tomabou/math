import GMP.Time.Search.Cursors
import GMP.Panels.AncestryData

/-!
# One pass over the creation records, in reverse

The cell indexed by a recorded wall receives a cursor for any
direct child. The accompanying cut row is either installed at its
new address or cleared at the dummy zero address.
-/

namespace GMP.Search.Frozen

open GMP.Graphic GMP.Cost GMP.Panels.Ancestry Cuts

abbrev Jump := ℕ × ℕ
abbrev Memo := Array Jump
abbrev Update := Jump × ℕ × Row
abbrev Source := ℕ × Tags.Table × Book
abbrev Stage := Source × Memo × Table

def memo (b : Memo) (i : ℕ) := b[i]?.getD (0,0)

def due (z : (ℕ × ℕ) × Book) : Run ℕ :=
  Cost.bind (Cost.read z.2.rows z.1.2 (0,0,0)) fun h =>
  branch (Cost.eq z.1.2 0) (fun _ => ret z.1.1) (fun _ => ret h.2.2)

theorem due_checked : Expr Bit due := by certify_cost

theorem due_eq (k i : ℕ) (q : Book) : due ((k,i),q) = ((if i=0 then k else (q.row i).2.2),4) := by
  by_cases h : i=0 <;> simp [due,Cost.bind,Cost.read,branch,Cost.eq,h,ret,Book.row]

def testGap (z : (ℕ × ℕ) × Header × ℕ × Jump) : Run Update :=
  let h := z.2.1
  let a := z.2.2.1
  let p := z.2.2.2
  branch (Cost.lt h.2.2 z.1.2)
    (fun _ => branch (Cost.eq p.1 0)
      (fun _ => ret ((h.1,h.1),h.1,(0,h.2.1,a,h.1,0)))
      (fun _ => ret ((z.1.1,p.2),z.1.1,(0,h.2.1,a,h.1,p.1))))
    (fun _ => ret (p,0,Row.blank))

theorem testGap_checked : Expr Bit testGap := by certify_cost

def message (i k : ℕ) (h : Header) (a : ℕ) (p : Jump) : Update :=
  if h.2.2 < k then
    let key := if p.1=0 then h.1 else i
    ((key,if p.1=0 then key else p.2),key,(0,h.2.1,a,h.1,p.1))
  else (p,0,Row.blank)

theorem gap_eq (i k : ℕ) (h : Header) (a : ℕ) (p : Jump) :
    testGap ((i,k),h,a,p) = (message i k h a p,if h.2.2 < k then 4 else 2) := by
  by_cases e : p.1=0 <;> by_cases t : h.2.2 < k <;>
    simp [testGap,message,branch,Cost.eq,Cost.lt,ret,e,t]

def inspect (z : ℕ × Source × Memo) : Run Update :=
  let q := z.2.1.2.2
  Cost.bind (Cost.read q.links z.1 0) fun i =>
  Cost.bind (due ((z.2.1.1,i),q)) fun k =>
  Cost.bind (Cost.read q.rows z.1 (0,0,0)) fun h =>
  Cost.bind (Cost.read z.2.1.2.1 h.2.1 (Tags.Entry.idle false)) fun t =>
  Cost.bind (Cost.read z.2.2 i (0,0)) fun p =>
  testGap ((z.1,k),h,t.height,p)

theorem inspect_checked : Expr Bit inspect := by certify_cost [due_checked,testGap_checked]

def deadline (q : Book) (k i : ℕ) := if q.link i = 0 then k else (q.row (q.link i)).2.2

theorem inspect_eq (j k : ℕ) (p : Tags.Table) (q : Book) (b : Memo) :
    inspect (j,(k,p,q),b) =
      (message j (deadline q k j) (q.row j) (Tags.get p (q.row j).2.1).height
        (memo b (q.link j)),13+(if (q.row j).2.2 < deadline q k j then 4 else 2)) := by
  simp only [inspect,Cost.bind,Cost.read,due_eq,gap_eq,deadline,Book.link,Union.elt,Book.row,
    Tags.get,memo,Prod.mk.injEq]
  have e (x : ℕ) : 1 + (4 + (1 + (1 + (1 + x + 1) + 1) + 1) + 1) + 1 = 13 + x := by omega
  exact ⟨rfl,e _⟩

def install (z : (ℕ × Update) × Stage) : Run Stage :=
  Cost.bind (Cost.edit ((z.2.1,z.1.2.2,z.2.2.2),z.2.2.1) z.1.1 z.1.2.1) fun u =>
  Cost.bind (Cost.edit ((u.1.1,u.2),u.1.2.2) u.1.2.1.1 u.1.2.1.2) fun v =>
  ret (v.1.1,v.1.2,v.2)

theorem install_checked : Checked Bit install := by certify_cost

theorem install_eq (i : ℕ) (y : Update) (s : Source) (b : Memo) (d : Table) :
    install ((i,y),s,b,d) = ((s,b.setIfInBounds i y.1,d.setIfInBounds y.2.1 y.2.2),4) := rfl

def step (z : ℕ × Stage) : Run Stage :=
  let q := z.2.1.2.2
  Cost.bind (Cost.add z.1 1) fun h =>
  Cost.bind (Cost.sub q.count h) fun i =>
  Cost.bind (Cost.add q.dim i) fun j =>
  Cost.bind (inspect (j,z.2.1,z.2.2.1)) fun y =>
  install ((j,y),z.2)

theorem step_checked : Checked Bit step := by certify_cost [inspect_checked,install_checked]

end GMP.Search.Frozen
