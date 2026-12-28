import GMP.Panels.Probe
import GMP.Time.Checked

/-!
# Scalar controller for a pending-row probe

A request contains the panel and the two column indices, a selector
for the first column, the second column or their sum, and an optional
forbidden color. A successful search also reads the two scalar entries
and the current color of its row. Everything else in a comparison is
computed below by checked scalar code.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost

abbrev Keys := ℕ × ℕ × ℕ
abbrev Request := Keys × ℕ × Bool × ℕ
abbrev Reply := Bool × ℕ × ℕ × Bit × Bit
abbrev Signal := ℕ × ℕ × ℕ
abbrev Replies := Reply × Reply × Reply × Reply × Reply

theorem scalarReply : Scalar Bit Reply := .pair .bit (.pair .index (.pair .index (.pair .field .field)))
theorem scalarKeys : Scalar Bit Keys := .pair .index (.pair .index .index)
theorem scalarRequest : Scalar Bit Request := .pair scalarKeys (.pair .index (.pair .bit .index))

/-- Test whether two incident rows have zero determinant. -/
def dependent (a z : Reply) : Run Bool :=
  bind (fmul a.2.2.2.1 z.2.2.2.2) fun x =>
  bind (fmul z.2.2.2.1 a.2.2.2.2) fun y =>
  bind (fsub x y) fun d =>
  isZero d

/-- Codes 0 and 1 delete a column, 2 certifies E, 3 certifies S and
4 descends. An S signal also carries a representative of the lower color. -/
def down (a z : Reply) : Run Signal := ret (4,a.2.1,z.2.1)

def outside (a b z : Reply) : Run Signal :=
  branch (dependent a z) (fun _ => down b z) (fun _ => down a z)

def finish (a b u v : Reply) : Run Signal :=
  branch (Cost.eq a.2.2.1 b.2.2.1) (fun _ =>
    branch (ret u.1) (fun _ => outside a b u) (fun _ =>
      branch (ret v.1) (fun _ => outside a b v)
        (fun _ => ret (3,a.2.2.1,a.2.1)))) (fun _ => down a b)

def second (a b e : Reply) : Run Reply :=
  branch (isZero a.2.2.2.2) (fun _ => ret b) (fun _ => ret e)

def decideRows (a b e u v : Reply) : Run Signal :=
  branch (ret a.1) (fun _ =>
    branch (ret b.1) (fun _ =>
      branch (ret e.1) (fun _ =>
        bind (second a b e) fun z => finish a z u v)
        (fun _ => ret (2,0,0)))
      (fun _ => ret (1,0,0)))
    (fun _ => ret (0,0,0))

def controller (z : Replies) : Run Signal :=
  decideRows z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

section Syntax

variable {T : Type} {a b z e u v : T → Reply}

theorem dependent_checked (ha : View Bit a) (hz : View Bit z) :
    Expr Bit (fun s => dependent (a s) (z s)) := by
  apply Expr.bind (p := fun s => fmul (a s).2.2.2.1 (z s).2.2.2.2)
    (q := fun s : T × Bit =>
      bind (fmul (z s.1).2.2.2.1 (a s.1).2.2.2.2) fun y =>
      bind (fsub s.2 y) fun d => isZero d)
  · exact .field .mul ha.snd.snd.snd.fst hz.snd.snd.snd.snd
  apply Expr.bind (p := fun s : T × Bit => fmul (z s.1).2.2.2.1 (a s.1).2.2.2.2)
    (q := fun s : (T × Bit) × Bit => bind (fsub s.1.2 s.2) fun d => isZero d)
  · exact .field .mul (.comp (p := fun s : T × Bit => s.1) (.fst .arg) hz.snd.snd.snd.fst)
      (.comp (p := fun s : T × Bit => s.1) (.fst .arg) ha.snd.snd.snd.snd)
  exact .bind (q := fun s => isZero s.2)
    (.field .sub (.snd (.fst .arg)) (.snd .arg)) (.isZero (.snd .arg))

theorem down_checked (ha : View Bit a) (hz : View Bit z) :
    Expr Bit (fun s => down (a s) (z s)) :=
  .value scalarKeys (.pair (.lit .index 4) (.pair ha.snd.fst hz.snd.fst))

theorem outside_checked (ha : View Bit a) (hb : View Bit b) (hz : View Bit z) :
    Expr Bit (fun s => outside (a s) (b s) (z s)) :=
  .branch (dependent_checked ha hz) (down_checked hb hz) (down_checked ha hz)


theorem finish_checked (ha : View Bit a) (hb : View Bit b)
    (hu : View Bit u) (hv : View Bit v) :
    Expr Bit (fun s => finish (a s) (b s) (u s) (v s)) :=
  .branch (.idx .eq ha.snd.snd.fst hb.snd.snd.fst)
    (.branch (.value .bit hu.fst) (outside_checked ha hb hu)
      (.branch (.value .bit hv.fst) (outside_checked ha hb hv)
        (.value scalarKeys (.pair (.lit .index 3) (.pair ha.snd.snd.fst ha.snd.fst)))))
    (down_checked ha hb)

theorem second_checked (ha : View Bit a) (hb : View Bit b) (he : View Bit e) :
    Expr Bit (fun s => second (a s) (b s) (e s)) :=
  .branch (.isZero ha.snd.snd.snd.snd)
    (.value scalarReply hb) (.value scalarReply he)

theorem decide_checked (ha : View Bit a) (hb : View Bit b) (he : View Bit e)
    (hu : View Bit u) (hv : View Bit v) :
    Expr Bit (fun s => decideRows (a s) (b s) (e s) (u s) (v s)) := by
  have cont : Expr Bit (fun s : T × Reply => finish (a s.1) s.2 (u s.1) (v s.1)) :=
    finish_checked (.comp (.fst .arg) ha) (.snd .arg)
      (.comp (.fst .arg) hu) (.comp (.fst .arg) hv)
  exact .branch (.value .bit ha.fst)
    (.branch (.value .bit hb.fst)
      (.branch (.value .bit he.fst) (.bind (second_checked ha hb he) cont)
        (.value scalarKeys (.lit scalarKeys (2,0,0))))
      (.value scalarKeys (.lit scalarKeys (1,0,0))))
    (.value scalarKeys (.lit scalarKeys (0,0,0)))

theorem controller_checked : Expr Bit controller :=
  decide_checked (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
    (.fst (.snd (.snd (.snd .arg)))) (.snd (.snd (.snd (.snd .arg))))

end Syntax

theorem dependent_cost (a z : Reply) : (dependent a z).2 = 7 := by
  rfl

theorem outside_cost (a b z : Reply) : (outside a b z).2 = 8 := by
  simp only [outside,branch,dependent_cost]
  split <;> rfl

theorem finish_cost (a b u v : Reply) : (finish a b u v).2 ≤ 12 := by
  by_cases same : a.2.2.1 = b.2.2.1 <;> cases hu : u.1 <;> cases hv : v.1 <;>
    simp [finish,branch,ret,Cost.eq,same,hu,hv,outside_cost,down]

theorem decide_cost (a b e u v : Reply) : (decideRows a b e u v).2 ≤ 18 := by
  have price : (second a b e).2 = 2 := by
    by_cases h : a.2.2.2.2 = 0 <;> simp [second,branch,isZero,ret,h]
  have cap := finish_cost a (second a b e).1 u v
  cases ha : a.1 <;> cases hb : b.1 <;> cases he : e.1 <;>
    simp only [decideRows,branch,ret,ha,hb,he,Bool.false_eq_true,ite_false,ite_true,
      bind_cost,price] <;> omega

theorem controller_cost (z : Replies) : (controller z).2 ≤ 18 :=
  decide_cost _ _ _ _ _

def routine : Routine Bit Replies Signal := ⟨controller,.observe controller_checked⟩

end GMP.Panels.Dispatch
