import GMP.Panels.Scan

/-!
# Execution equations for the central query loop
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors

variable {S : Type} (D : Trial S)
  {h cap count idx : ℕ} {qs : Buffer} {p : Payload S} {ij : Names}

theorem single_miss (cap count : ℕ) (entry : qs[idx]? = some ij)
    (miss : (D.run (p,h,ij)).1.2 = false) :
    let z := D.run (p,h,ij)
    single D idx (state h cap count qs p) = ((state h cap count qs z.1.1,false),z.2+4) := by
  simp only [single,state,Cost.bind,Cost.read,entry,Option.getD_some,frame,tally,
    branch,miss,ret,Bool.false_eq_true,ite_false,Prod.mk.injEq,true_and]
  omega

theorem single_hit (cap count : ℕ) (entry : qs[idx]? = some ij)
    (hit : (D.run (p,h,ij)).1.2 = true) :
    let z := D.run (p,h,ij)
    single D idx (state h cap count qs p) =
      ((state h cap (count+1) qs z.1.1,decide (count+1=cap)),z.2+8) := by
  simp only [single,state,Cost.bind,Cost.read,entry,Option.getD_some,frame,tally,
    branch,hit,ret,ite_true,add,Cost.eq,Prod.mk.injEq,true_and]
  omega

theorem segment_miss (cap count len : ℕ) (entry : qs[idx]? = some ij)
    (miss : (D.run (p,h,ij)).1.2 = false) :
    let z := D.run (p,h,ij)
    let t := segment D h cap count qs z.1.1 len (idx+1)
    segment D h cap count qs p (len+1) idx = (t.1,z.2+7+t.2) := by
  rw [segment,untilFrom,single_miss D cap count entry miss]
  rfl

theorem segment_full (len : ℕ) (entry : qs[idx]? = some ij)
    (hit : (D.run (p,h,ij)).1.2 = true) (full : count+1 = cap) :
    let z := D.run (p,h,ij)
    segment D h cap count qs p (len+1) idx =
      (state h cap (count+1) qs z.1.1,z.2+10) := by
  rw [segment,untilFrom,single_hit D cap count entry hit]
  simp only [full,decide_true,ite_true]

theorem segment_hit (len : ℕ) (entry : qs[idx]? = some ij)
    (hit : (D.run (p,h,ij)).1.2 = true) (under : count+1 ≠ cap) :
    let z := D.run (p,h,ij)
    let t := segment D h cap (count+1) qs z.1.1 len (idx+1)
    segment D h cap count qs p (len+1) idx = (t.1,z.2+11+t.2) := by
  rw [segment,untilFrom,single_hit D cap count entry hit]
  simp only [under,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem scan_zero (h : ℕ) (qs : Buffer) (p : Payload S) :
    scan D (state h 0 0 qs p) = (state h 0 0 qs p,2) := rfl

theorem scan_pos (h : ℕ) (qs : Buffer) (p : Payload S) (pos : 0 < cap) :
    let t := segment D h cap 0 qs p qs.size 0
    scan D (state h cap 0 qs p) = (t.1,t.2+2) := by
  simp only [scan,state,branch,Cost.eq,Nat.ne_of_gt pos,decide_false,Bool.false_eq_true,
    ite_false,segment,repeatUntil,Prod.mk.injEq,true_and]
  omega

def scratch (h : ℕ) : Buffer := Array.replicate (h+1) (0,0)

theorem prepare_eq (h cap : ℕ) (qs : Buffer) (s : Desk S) (o : Output) :
    let p := ((s,scratch h),o)
    let z := scan D (state h cap 0 qs p)
    (pass D).run (((h,cap),qs),s,o) = ((z.1.2,z.1.1.1.2.2.1),z.2+6+3*(h+1)) := by
  simp only [pass,prepare,Cost.bind,add,extend,alloc,launch,size,scratch,state,
    Prod.mk.injEq,true_and]
  omega

end GMP.Panels.Stack
