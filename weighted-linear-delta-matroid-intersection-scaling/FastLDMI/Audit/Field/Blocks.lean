import FastLDMI.Audit.Field.Compose
import FastLDMI.MM.Report

/-! Every quadrant uses its stored midpoint and full width. The
diagonal check is a paid sequence of bit tests and scalar additions. -/
namespace FastLDMI.Audit.FieldCheck.ready
open MM MM.Schur

set_option maxHeartbeats 800000
variable {F A B : Type} [Field F] [DecidableEq F]
  {D : ℕ → Prop} {m n : ℕ}

theorem fst : ready D (Expr.fst (F := F) (A := A) (B := B)) := ⟨rfl,True.intro⟩
theorem snd : ready D (Expr.snd (F := F) (A := A) (B := B)) := ⟨rfl,True.intro⟩

theorem zeros (d : D n) : ready D (Expr.zeros (A := A) (F := F) (n := n)) :=
  ⟨rfl,d,rfl,d,rfl,True.intro⟩

theorem eye (d : D n) : ready D (Expr.eye (A := A) (F := F) (n := n)) := by
  refine ⟨rfl,d,rfl,d,rfl,?_⟩
  repeat' first | rfl | constructor

theorem plus (d : D n) : ready D (Expr.plus (F := F) (n := n)) := by
  refine ⟨rfl,d,rfl,d,rfl,?_⟩
  repeat' first | rfl | constructor

theorem minus (d : D n) : ready D (Expr.minus (F := F) (n := n)) := by
  refine ⟨rfl,d,rfl,d,rfl,?_⟩
  repeat' first | rfl | constructor

theorem take (d : D n) (p q : Bool) : ready D (Expr.selectBlock (F := F) (n := n) p q) := by
  refine ⟨rfl,d,rfl,d,rfl,?_⟩
  repeat' first | rfl | constructor | exact d

theorem place (d : D n) (b : D (n+n)) (p q : Bool) :
    ready D (Expr.placeBlock (F := F) (n := n) p q) := by
  refine ⟨rfl,b,rfl,b,rfl,?_⟩
  repeat' first | rfl | constructor | exact d

theorem diagonal (d : D n) : ready D (Expr.diagonal (F := F) (n := n)) := by
  refine ⟨rfl,d,rfl,?_⟩
  repeat' first | rfl | constructor

theorem tally (d : D n) : ready D (Expr.countBits (F := F) (n := n)) := by
  refine ⟨rfl,d,rfl,?_⟩
  repeat' first | rfl | constructor

theorem all (d : D n) : ready D (Expr.allBits (F := F) (n := n)) := by
  exact ⟨rfl,rfl,⟨rfl,(tally (F := F) d).2,rfl,rfl,d,True.intro⟩,True.intro⟩

end FastLDMI.Audit.FieldCheck.ready
