import GMP.Time.Search.Arguments
import GMP.Time.Search.Effect

/-!
# Executable Grow, merger, and stopping branches

The two calls consume a single ordered key. All searches for a
common ancestor, every directory splice, and the charge for retaining
the operation journal take place inside the charged write.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

def growRun (s : LowerIndex) : Run Return :=
  Cost.bind (growArgs s) fun p =>
  Cost.bind (Core.write prepareLower (p,s.1.2)) fun u =>
  ret (u,go)

def joinRun (s : UpperIndex) : Run Return :=
  Cost.bind (joinArgs s) fun p =>
  branch (ret p.2)
    (fun _ =>
      Cost.bind (Core.write prepareUpper (p.1,s.1.2)) fun u =>
      ret (u,go))
    (fun _ => halt (s.1.2,p.1))

theorem growRun_checked : Checked Bit growRun := by
  unfold growRun go
  certify_cost [growArgs_checked,write_checked prepareLower_checked]

theorem joinRun_checked : Checked Bit joinRun := by
  unfold joinRun go
  certify_cost [joinArgs_checked,write_checked prepareUpper_checked,halt_checked]

variable {n m k h i j : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}

theorem growRun_effect {p : Call × ℕ × Bool} (args : (growArgs ((k,q),i,j)).1 = p)
    (a : Written G s t k x y w fn q (Core.write prepareLower (p,q))) :
    Effect G s t k fn q (.done w) (growRun ((k,q),i,j)) := by
  have bound := growArgs_cost ((k,q),i,j)
  simp only [growRun,Cost.bind,args,ret]
  exact a.effect (by omega)

theorem joinRun_effect (args : (joinArgs ((k,q),h,i,j)).1 = (call t k x y,true))
    (a : Written G s t k x y w fn q (Core.write prepareUpper (call t k x y,q))) :
    Effect G s t k fn q (.done w) (joinRun ((k,q),h,i,j)) := by
  have bound := joinArgs_cost ((k,q),h,i,j)
  simp only [joinRun,Cost.bind,args,ret,branch,ite_true]
  exact a.effect (by omega)

theorem joinRun_stop (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (fn : Node n m → Physical.Code (Node n m))
    (args : (joinArgs ((k,q),h,i,j)).1 = (call t k x y,false)) :
    Effect G s t k fn q (.hit t k x y) (joinRun ((k,q),h,i,j)) := by
  have bound := joinArgs_cost ((k,q),h,i,j)
  simp only [joinRun,Cost.bind,args,ret,branch,Bool.false_eq_true,ite_false,halt_eq]
  exact .stop (by omega)

end GMP.Search.Change.Core
