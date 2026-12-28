import GMP.Panels.Mission

/-!
# Equations of the one-level controller
-/

namespace GMP.Panels.Short

open GMP.Cost Colors Dispatch Stack

variable {S : Type} (q : Directory S) (H : Tools S) (I : Inspect S)

def runFrom (d : ℕ) (ij : Names) (m : Bool × Issue) (s : Desk S) (a : Buffer)
    (fuel index : ℕ) : Run (Flight S) :=
  untilFrom (fun _ => tick q H I) fuel index ((((d,ij),m),s),a)

variable (d : ℕ) (ij : Names) (m : Bool × Issue) (s : Desk S) (a : Buffer)
  (fuel index : ℕ)

theorem run_success (t : Issue) :
    runFrom q H I 0 ij (true,t) s a (fuel+1) index =
      (((((0,ij),true,t),s),a),5) := rfl

theorem run_repair (t : Issue) :
    let r := H.repair.run (s.1,t)
    runFrom q H I 0 ij (false,t) s a (fuel+1) index =
      (((((0,ij),false,t),r.1,s.2),a),r.2+5) := by
  simp only [runFrom,untilFrom,tick,Cost.eq,decide_true,branch,ite_true,land,
    ret,Bool.false_eq_true,ite_false,frame,Prod.mk.injEq,true_and]
  omega

theorem tick_positive (pos : 0 < d) :
    let z := I.run (s.1,d-1,ij)
    let r := follow q ((((((d,ij),m),a),s.2),d-1),z.1)
    tick q H I ((((d,ij),m),s),a) = (r.1,z.2+r.2+5) := by
  simp only [tick,branch,Cost.eq,Nat.ne_of_gt pos,decide_false,Bool.false_eq_true,
    ite_false,Cost.bind,sub,frame,Prod.mk.injEq,true_and]
  omega

theorem follow_stop {z : Alert} (halt : z.1.1 < 4) :
    let r := react q (s,(d,ij),z.1)
    follow q ((((((d,ij),m),a),s.2),d-1),s.1,z) =
      ((((((d,ij),false,none),r.1.1),a),true),r.2+2) := by
  simp only [follow,branch,lt,halt,decide_true,ite_true,settle,frame,
    Prod.mk.eta,Prod.mk.injEq,true_and]
  omega

theorem follow_go {z : Alert} (go : 4 ≤ z.1.1) :
    follow q ((((((d,ij),m),a),s.2),d-1),s.1,z) =
      ((((((d-1,z.1.2),taskAfter m z),s),a.setIfInBounds (d-1) z.1.2),false),5) := by
  by_cases direct : z.1.1 = 4 <;>
    simp [follow,branch,lt,not_lt_of_ge go,moveTo,Cost.eq,direct,Short.move,
      edit,write,taskAfter]

theorem run_stop (pos : 0 < d)
    (halt : (I.run (s.1,d-1,ij)).1.2.1.1 < 4) :
    let z := I.run (s.1,d-1,ij)
    let r := react q ((z.1.1,s.2),(d,ij),z.1.2.1)
    runFrom q H I d ij m s a (fuel+1) index =
      (((((d,ij),false,none),r.1.1),a),z.2+r.2+9) := by
  rw [runFrom,untilFrom,tick_positive q H I _ _ _ _ _ pos]
  have f := follow_stop q d ij m ((I.run (s.1,d-1,ij)).1.1,s.2) a halt
  simp only [Prod.mk.eta] at f
  rw [f]
  simp only [ite_true,Prod.mk.injEq,true_and]
  omega

theorem run_go (pos : 0 < d)
    (go : 4 ≤ (I.run (s.1,d-1,ij)).1.2.1.1) :
    let z := I.run (s.1,d-1,ij)
    let r := runFrom q H I (d-1) z.1.2.1.2 (taskAfter m z.1.2) (z.1.1,s.2)
      (a.setIfInBounds (d-1) z.1.2.1.2) fuel (index+1)
    runFrom q H I d ij m s a (fuel+1) index = (r.1,z.2+13+r.2) := by
  rw [runFrom,untilFrom,tick_positive q H I _ _ _ _ _ pos]
  have f := follow_go q d ij m ((I.run (s.1,d-1,ij)).1.1,s.2) a go
  simp only [Prod.mk.eta] at f
  rw [f]
  rfl

end GMP.Panels.Short
