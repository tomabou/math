import GMP.Panels.Tick

/-!
# Local execution equations for the indexed loop
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors Dispatch

variable {S : Type} (D : Service S) (h f d : ℕ) (s : Desk S) (a : Buffer)
  {ij : Names}

theorem tick_zero :
    tick D (cursor h f 0 false s a) = ((cursor h f 0 true s a,true),2) := rfl

theorem tick_nonzero (pos : 0 < d) (read : a[d]? = some ij) :
    let z := Dispatch.attempt D (s,d,ij)
    let r := proceed ((((h,f,d),false),a),z.1)
    tick D (cursor h f d false s a) = (r.1,z.2 + r.2 + 5) := by
  simp only [tick,cursor,branch,Cost.eq,Nat.ne_of_gt pos,decide_false,
    Bool.false_eq_true,ite_false,Cost.bind,Cost.read,read,Option.getD_some,frame]
  congr 1
  omega

theorem tick_go (pos : 0 < d) (read : a[d]? = some ij) (next : Names)
    (verdict : (Dispatch.attempt D (s,d,ij)).1.2 = (true,next)) :
    let z := Dispatch.attempt D (s,d,ij)
    tick D (cursor h f d false s a) =
      ((cursor h f (d-1) false z.1.1 (a.setIfInBounds (d-1) next),false),z.2+9) := by
  rw [tick_nonzero D h f d s a pos read]
  simp only [proceed,branch,ret,verdict,ite_true,sub,Cost.bind,edit,write,cursor]

theorem tick_back (pos : 0 < d) (read : a[d]? = some ij)
    (verdict : (Dispatch.attempt D (s,d,ij)).1.2 = (false,0,0)) (below : d ≠ h) :
    let z := Dispatch.attempt D (s,d,ij)
    tick D (cursor h f d false s a) = ((cursor h f (d+1) false z.1.1 a,false),z.2+10) := by
  rw [tick_nonzero D h f d s a pos read]
  simp only [proceed,branch,ret,verdict,Bool.false_eq_true,ite_false,Cost.eq,
    below,decide_false,add,Cost.bind]

theorem tick_stop (pos : 0 < h) (read : a[h]? = some ij)
    (verdict : (Dispatch.attempt D (s,h,ij)).1.2 = (false,0,0)) :
    let z := Dispatch.attempt D (s,h,ij)
    tick D (cursor h f h false s a) = ((cursor h f h false z.1.1 a,true),z.2+8) := by
  rw [tick_nonzero D h f h s a pos read]
  simp only [proceed,branch,ret,verdict,Bool.false_eq_true,ite_false,
    Cost.eq,decide_true,ite_true]

/-- A suffix of a loop run, with an arbitrary current loop index. -/
def span (fuel index : ℕ) : Run (Cursor S) :=
  untilFrom (fun _ => tick D) fuel index (cursor h f d false s a)

theorem span_source (fuel index : ℕ) :
    span D h f 0 s a (fuel+1) index = (cursor h f 0 true s a,4) := rfl

theorem span_stop (fuel index : ℕ) (pos : 0 < h) (read : a[h]? = some ij)
    (verdict : (Dispatch.attempt D (s,h,ij)).1.2 = (false,0,0)) :
    let z := Dispatch.attempt D (s,h,ij)
    span D h f h s a (fuel+1) index = (cursor h f h false z.1.1 a,z.2+10) := by
  rw [span,untilFrom,tick_stop D h f s a pos read verdict]
  rfl

theorem span_back (fuel index : ℕ) (pos : 0 < d) (read : a[d]? = some ij)
    (verdict : (Dispatch.attempt D (s,d,ij)).1.2 = (false,0,0)) (below : d ≠ h) :
    let z := Dispatch.attempt D (s,d,ij)
    let r := span D h f (d+1) z.1.1 a fuel (index+1)
    span D h f d s a (fuel+1) index = (r.1,z.2+13+r.2) := by
  rw [span,untilFrom,tick_back D h f d s a pos read verdict below]
  rfl

theorem span_go (fuel index : ℕ) (pos : 0 < d) (read : a[d]? = some ij) (next : Names)
    (verdict : (Dispatch.attempt D (s,d,ij)).1.2 = (true,next)) :
    let z := Dispatch.attempt D (s,d,ij)
    let r := span D h f (d-1) z.1.1 (a.setIfInBounds (d-1) next) fuel (index+1)
    span D h f d s a (fuel+1) index = (r.1,z.2+12+r.2) := by
  rw [span,untilFrom,tick_go D h f d s a pos read next verdict]
  rfl

end GMP.Panels.Stack
