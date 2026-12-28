import GMP.Panels.Early
import GMP.Time.Compose

/-!
# Ordered scalar search within one step

The order array is static. The second array records permissions,
which only decrease during a batch. Indices in the order array
are first-slot names. A shift of one selects a central exit.
-/

namespace GMP.Panels.Commit

open GMP.Cost

abbrev Drawer := Array ℕ × Array Bool
abbrev Caption := Face Spot × ℕ × ℕ
abbrev Scan (S : Type) := (Drawer × Caption) × S × ℕ
abbrev ListQuery (S : Type) := (Drawer × S) × Caption × ℕ

variable {S : Type} (E : Entry S)

def allowed (b : Drawer) (x : ℕ) := b.2[x]?.getD false
def item (b : Drawer) (i : ℕ) := b.1[i]?.getD 0

def tryExit (p : ℕ × Scan S) : Run (Scan S × Bool) :=
  let m := p.2.1
  let w := m.2
  Cost.bind (Cost.add w.2.1 p.1) fun k =>
  Cost.bind (Cost.read m.1.1 k 0) fun first =>
  Cost.bind (Cost.add first w.2.2) fun x =>
  branch (Cost.read m.1.2 x false)
    (fun _ =>
      let z := frame (square E) ((m,x),p.2.2.1,w.1,false,x)
      (((z.1.1.1,z.1.2.1,z.1.1.2),z.1.2.2),z.2))
    (fun _ => ret (p.2,false))

def sweep (p : ListQuery S) : Run ((Drawer × S) × ℕ) :=
  let z := finiteUntil (tryExit E) (p.2.2,(p.1.1,p.2.1),p.1.2,0)
  (((z.1.1.1,z.1.2.1),z.1.2.2),z.2)

theorem tryExit_checked : Checked Bit (tryExit E) := by
  certify_cost [Checked.frame (W := (Drawer × Caption) × ℕ) (square_checked E)]

theorem sweep_checked : Checked Bit (sweep E) := by
  certify_cost [Checked.finiteUntil (tryExit_checked E)]

def go (s : S) (b : Drawer) (w : Caption) (len offset : ℕ) (old : ℕ := 0) :
    Run (Scan S) :=
  untilFrom (fun i z => tryExit E (i,z)) len offset ((b,w),s,old)

theorem sweep_eq (s : S) (b : Drawer) (w : Caption) (len : ℕ) :
    let z := go E s b w len 0
    sweep E ((b,s),w,len) = (((z.1.1.1,z.1.2.1),z.1.2.2),z.2) := rfl

theorem tryExit_yes (s : S) (b : Drawer) (w : Caption) (i x y : ℕ)
    (read : item b (w.2.1+i) + w.2.2 = x) (yes : allowed b x = true) :
    let r := square E (s,w.1,false,x)
    tryExit E (i,(b,w),s,y) = ((((b,w),r.1.1,x),r.1.2),r.2+8) := by
  subst x
  unfold allowed item at yes
  simp only [tryExit,Cost.bind,Cost.add,Cost.read,branch,frame,item,yes,ite_true,Prod.mk.injEq,true_and]
  omega

theorem tryExit_no (s : S) (b : Drawer) (w : Caption) (i x y : ℕ)
    (read : item b (w.2.1+i) + w.2.2 = x) (no : allowed b x = false) :
    tryExit E (i,(b,w),s,y) = ((((b,w),s,y),false),8) := by
  subst x
  unfold allowed item at no
  simp [tryExit,Cost.bind,Cost.add,Cost.read,branch,ret,no]

end GMP.Panels.Commit
