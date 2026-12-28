import GMP.Time.Search.Test

/-!
# Calendar filters for the Grow and Join slots

A filter accepts exactly a live HI event, with no precondition
on the supplied key. In particular a report on an absorbed
block or a slot which never existed can be discarded.
-/

namespace GMP.Search.Change.Core

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev LowerIndex := (ℕ × Core) × ℕ × ℕ
abbrev UpperIndex := (ℕ × Core) × ℕ × ℕ × ℕ

def growEnds (s : LowerIndex) : Run (ℕ × ℕ) :=
  Cost.bind (slot (s.1.2,s.1.1,s.2.1)) fun x =>
  Cost.bind (target (s.1.2,s.2.2)) fun y =>
  ret (x,y)

def joinEnds (s : UpperIndex) : Run (ℕ × ℕ) :=
  Cost.bind (Cost.mul 2 s.1.1) fun v =>
  Cost.bind (Cost.add v 1) fun d =>
  Cost.bind (Cost.sub d s.2.1) fun p =>
  Cost.bind (slot (s.1.2,s.2.1,s.2.2.1)) fun x =>
  Cost.bind (slot (s.1.2,p,s.2.2.2)) fun y =>
  ret (x,y)

def during (s : ℕ × ℕ) : Run Bool :=
  Cost.bind (Cost.mul 2 s.1) fun v =>
  Cost.bind (Cost.add v 1) fun d =>
  Cost.bind (Cost.lt s.1 s.2) fun lo =>
  Cost.bind (Cost.le s.2 d) (Cost.conj lo)

def testLower (s : LowerIndex) : Run Bool :=
  Cost.bind (growEnds s) fun pair => two free (s.1.2,pair)

def testUpper (s : UpperIndex) : Run Bool :=
  Cost.bind (during (s.1.1,s.2.1)) fun today =>
  Cost.bind (joinEnds s) fun pair =>
  Cost.bind (two crossing (s.1.2,pair)) (Cost.conj today)

theorem growEnds_checked : Expr Bit growEnds := by certify_cost [slot_checked,target_checked]
theorem joinEnds_checked : Expr Bit joinEnds := by certify_cost [slot_checked]
theorem during_checked : Expr Bit during := by certify_cost

theorem testLower_checked : Expr Bit testLower := by
  certify_cost [growEnds_checked,two_checked free_checked]

theorem testUpper_checked : Expr Bit testUpper := by
  certify_cost [during_checked,joinEnds_checked,two_checked crossing_checked]

theorem growEnds_cost (s : LowerIndex) : (growEnds s).2 ≤ 13 := by
  have := slot_cost s.1.2 s.1.1 s.2.1
  simp only [growEnds,Cost.bind,target,Cost.read,ret]
  omega

theorem joinEnds_cost (s : UpperIndex) : (joinEnds s).2 ≤ 28 := by
  have := slot_cost s.1.2 s.2.1 s.2.2.1
  have := slot_cost s.1.2 (2*s.1.1+1-s.2.1) s.2.2.2
  simp only [joinEnds,Cost.bind,Cost.mul,Cost.add,Cost.sub,ret]
  omega

theorem during_eq (k h : ℕ) :
    during (k,h) = (decide (k < h) && decide (h ≤ 2*k+1),9) := rfl

theorem testLower_cost (s : LowerIndex) : (testLower s).2 ≤ 196 := by
  have h := growEnds_cost s
  have bound : (two free (s.1.2,(growEnds s).1)).2 ≤ 4+178 :=
    (two_cost _ _ _ _).trans (Nat.add_le_add_left (free_cost _ _ _) _)
  simp only [testLower,Cost.bind]
  omega

theorem testUpper_cost (s : UpperIndex) : (testUpper s).2 ≤ 233 := by
  have h := joinEnds_cost s
  have bound : (two crossing (s.1.2,(joinEnds s).1)).2 ≤ 4+188 :=
    (two_cost _ _ _ _).trans (Nat.add_le_add_left (crossing_cost _ _ _) _)
  simp only [testUpper,Cost.bind,Cost.conj,during_eq]
  omega

variable {n m k h i j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}

namespace Ready

variable (a : q.Ready G s t fn)
include a

theorem growEnds_eq (k i j : ℕ) :
    (growEnds ((k,q),i,j)).1 =
      (((t.vl.read k i).map num).getD 0,(((config G.matrix s).input[j]?).map num).getD 0) := by
  simp only [growEnds,Cost.bind,a.slot_val,a.target_val,ret]

theorem joinEnds_eq (k h i j : ℕ) :
    (joinEnds ((k,q),h,i,j)).1 =
      (((t.vl.read h i).map num).getD 0,((t.vl.read (2*k+1-h) j).map num).getD 0) := by
  simp only [joinEnds,Cost.bind,Cost.mul,Cost.add,Cost.sub,a.slot_val,ret]

theorem testLower_eq (hs : UMP.Independent G.matrix s) (k i j : ℕ) :
    (testLower ((k,q),i,j)).1 = true ↔ (machine G.matrix s).Free t k i j := by
  simp only [testLower,Cost.bind,a.growEnds_eq,two_val,Model.Free]
  refine exists_congr fun x => exists_congr fun y => ?_
  exact and_congr_right fun r => and_congr_right fun h => a.free_val hs r h

theorem testUpper_eq (hs : UMP.Independent G.matrix s) (k h i j : ℕ) :
    (testUpper ((k,q),h,i,j)).1 = true ↔
      k < h ∧ h ≤ 2*k+1 ∧ (machine G.matrix s).Edge t h i (2*k+1-h) j := by
  simp only [testUpper,Cost.bind,during_eq,Cost.conj,Bool.and_eq_true,decide_eq_true_eq,
    a.joinEnds_eq,two_val,a.crossing_val hs,Model.Edge]
  rw [and_assoc]
  exact and_congr_right fun lo => and_congr_right fun _ =>
    (and_iff_right (show 2*k+1-h ≤ h by omega)).symm

end Ready
end GMP.Search.Change.Core
