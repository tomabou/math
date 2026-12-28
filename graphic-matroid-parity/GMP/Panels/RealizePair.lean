import GMP.Panels.Choice

/-!
# Realizing both slots at a level

The lower and upper pairs are fixed for these two operations. At
the center the first slot is the common entrance. The second slot
selects a physical record and determines both resulting indices.
-/

namespace GMP.Panels.Commit

open GMP.Cost UMP.Root

abbrev Pair (X : Type) := X × X

def both {X Y : Type} (f : X → Y) (p : Pair X) : Pair Y := (f p.1,f p.2)

abbrev Scene (X : Type) := ℕ × Pair X × Pair X × Pair X
abbrev PairCall (S : Type) := (Book × S) × ℕ × Scene ℕ
abbrev Before := ℕ × ℕ × Pair ℕ × Pair ℕ

variable {S R X : Type} {n : ℕ} (E : Staged S)

def center (z : (Book × S) × Scene ℕ) : Run ((Book × S) × Pair ℕ) :=
  let w := z.2
  let p := w.2.2.1
  Cost.bind (resolve E (z.1,p.2,w.1,(false,p.1),w.2.1,w.2.2.2)) fun y =>
  Cost.bind (Cost.sub y.2 1) fun x => ret (y.1,x,y.2)

def inner (z : (Book × S) × Scene ℕ) : Run ((Book × S) × Pair ℕ) :=
  let w := z.2
  let p := w.2.2.1
  let ctx := (p.2,w.1,w.2.1,w.2.2.2)
  Cost.bind (frame (resolve E) (ctx,z.1,p.1,w.1,(false,p.2),w.2.1,w.2.2.2)) fun a =>
  let q := a.1
  let b := frame (resolve E) (a.2.2,a.2.1,q.1,q.2.1,(true,a.2.2),q.2.2.1,q.2.2.2)
  ((b.1.2.1,b.1.1,b.1.2.2),b.2)

def choose (z : PairCall S) : Run ((Book × S) × Pair ℕ) :=
  branch (Cost.eq z.2.2.1 z.2.1)
    (fun _ => center E (z.1,z.2.2)) (fun _ => inner E (z.1,z.2.2))

theorem center_checked : Checked Bit (center E) := by
  certify_cost [resolve_checked E]

theorem inner_checked : Checked Bit (inner E) := by
  certify_cost [Checked.frame (W := Before) (resolve_checked E),
    Checked.frame (W := ℕ) (resolve_checked E)]

theorem choose_checked : Checked Bit (choose E) := by
  certify_cost [center_checked E,inner_checked E]

variable (z : Book × S) (h d : ℕ) (l p r : Pair ℕ)

theorem choose_last :
    let t := resolve E (z,p.2,h,(false,p.1),l,r)
    choose E (z,h,h,l,p,r) = ((t.1.1,t.1.2-1,t.1.2),t.2+5) := by
  simp only [choose,Cost.eq,branch,decide_true,ite_true,center,Cost.bind,Cost.sub,ret,
    Prod.mk.injEq,true_and]
  omega

theorem choose_below (below : d ≠ h) :
    let a := resolve E (z,p.1,d,(false,p.2),l,r)
    let t := resolve E (a.1.1,p.2,d,(true,a.1.2),l,r)
    choose E (z,h,d,l,p,r) = ((t.1.1,a.1.2,t.1.2),a.2+t.2+3) := by
  simp only [choose,Cost.eq,branch,below,decide_false,Bool.false_eq_true,ite_false,inner,
    Cost.bind,frame,Prod.mk.injEq,true_and]
  omega

end GMP.Panels.Commit
