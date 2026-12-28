import GMP.Press.Line

/-! # Reading a two-by-two pivot -/

namespace GMP.Press

open GMP.Cost GMP.Panels GMP.Panels.Commit GMP.Queries GMP.Near.Fixed GMP.Plugs
open GMP.Panels.FrozenChart

variable {W : Type} {ask : Plugs.Get W} {c d i q : ℕ}
  {a : Bool} {v : Plugs.Source W} {U : Plugs.Store} {g : Dispatch.Advance}

abbrev Names := ℕ × ℕ

def duo (ask : Plugs.Get W) (z : Kit W × Bool × Names) : Run (Kit W × Axis.Pair) :=
  Cost.bind (Cost.frame (record ask) ((z.2.1,z.2.2.2),z.1,z.2.1,z.2.2.1)) fun u =>
  Cost.bind (Cost.frame (record ask) (u.2.2,u.2.1,u.1)) fun w =>
  ret (w.2.1,w.1,w.2.2)

def column (ask : Plugs.Get W) (z : Kit W × Dispatch.Advance) : Run (Kit W × Axis.Cell) :=
  Cost.bind (Cost.frame (duo ask) (z.2.2.2.2,z.1,false,z.2.2.2.1)) fun u =>
  Cost.bind (Cost.frame (duo ask) (u.2.2,u.2.1,true,u.1)) fun w =>
  ret (w.2.1,w.1,w.2.2)

theorem duo_checked (ask : Plugs.Get W) : Checked Bit (duo ask) := by
  certify_cost [record_checked ask]

theorem column_checked (ask : Plugs.Get W) : Checked Bit (column ask) := by
  certify_cost [duo_checked ask]

variable {u : Kit W} {b : Bool} {j : ℕ} {x y : Axis.Face} {r t : Axis.Pair}

theorem duo_spec
    (l : (record ask (u,b,i)).1 = (u,x) ∧ (record ask (u,b,i)).2 ≤ c)
    (s : (record ask (u,b,j)).1 = (u,y) ∧ (record ask (u,b,j)).2 ≤ c) :
    (duo ask (u,b,i,j)).1 = (u,x,y) ∧ (duo ask (u,b,i,j)).2 ≤ 2*c+2 := by
  simp only [duo,Cost.bind,frame,l.1,s.1,ret]
  have := l.2
  have := s.2
  exact ⟨trivial,by omega⟩

theorem column_spec
    (l : (duo ask (u,false,g.2.2.1)).1 = (u,r) ∧ (duo ask (u,false,g.2.2.1)).2 ≤ c)
    (s : (duo ask (u,true,g.2.2.2)).1 = (u,t) ∧ (duo ask (u,true,g.2.2.2)).2 ≤ c) :
    (column ask (u,g)).1 = (u,r,t) ∧ (column ask (u,g)).2 ≤ 2*c+2 := by
  simp only [column,Cost.bind,frame,l.1,s.1,ret]
  have := l.2
  have := s.2
  exact ⟨trivial,by omega⟩

def sheet (z : (ℕ × ℕ) × Axis.Cell) : Anchor.Tuple 3 :=
  let sign := decide ((z.1.2+1)%2 = 0)
  (Cords.leaves (z.1.1,Cords.sign (sign,z.2.1.1.2)),
    Cords.leaves (z.1.1,Cords.sign (sign,z.2.1.2.2)))

def sheetCode : Formula Bit sheet := by fixed_formula [Cords.leavesCode,Cords.signCode]

end GMP.Press
