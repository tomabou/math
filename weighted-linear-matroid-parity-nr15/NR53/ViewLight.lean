import NR53.PrismWire
import NR53.Drive
import NR53.HeldCommand

/-! The physical table has a source at address zero. The following reader works in original coordinates, leaving internal entries in place and hiding them at scan time. Truncation handles the entire total array, not just the queries used in a correctness proof. -/
set_option autoImplicit false
namespace NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F]
namespace Scope
variable {S : Type}
open Held Windows.Pending
variable {n m w i j : ℕ} {z : Frame F}
open Front
variable {y : Drive F}

abbrev Plate (F : Type) := (Frame F × Tariff F) × (ℕ × ℕ) × Mem ℤ × Mem ℕ

def plate (y : Drive F) (z : Frame F) : Plate F := ((z,neutral F),y.1.1.1,y.1.2,y.1.1.2.1)

def shine (w : ℕ) (v : Plate F) : Grid F := fun i j =>
  if i < v.2.1.2 then
    if j < v.2.1.1 then
      if assessed v.1.2 v.2.2.1 i + assessed v.1.2 v.2.2.1 j = 0 then
        if v.2.2.2 i = v.2.2.2 j then 0 else physical w v.1.1 (i+1) (j+1)
      else 0
    else 0
  else 0

theorem wire_shine {p : ℕ → X → Plate F} {i j : ℕ → X → ℕ}
    (c : Wire F p) (a : Wire F i) (b : Wire F j) :
    Wire F (fun w x => shine w (p w x) (i w x) (j w x)) := by
  have u := c.snd.snd.fst
  have z := c.snd.snd.snd
  have y := (z.get a).eq (z.get b)
  have t := wire_assessed c.fst.snd u a b
  have e := wire_physical c.fst.fst (a.inc (.num 1)) (b.inc (.num 1))
  exact (a.lt c.snd.fst.snd).test
    ((b.lt c.snd.fst.fst).test (t.test (y.test (.lit 0) e) (.lit 0)) (.lit 0)) (.lit 0)

structure Drawn (w : ℕ) (y : Drive F) (z : Frame F) : Prop where
  good : Stored z w
  rows : y.1.1.1.2 + 1 ≤ z.1.1
  cols : y.1.1.1.1 + 1 ≤ z.1.2
  entry : ∀ i < y.1.1.1.2, ∀ j < y.1.1.1.1, y.1.2 i + y.1.2 j = 0 →
    (if y.1.1.2.1 i = y.1.1.2.1 j then 0 else Held.view z (i+1) (j+1)) = y.1.1.2.2.1 i j

theorem Drawn.exact (q : Drawn w y z) :
    shine w (plate y z) = (litData y).2.2.1 := by
  funext i j
  by_cases h : i < y.1.1.1.2
  · by_cases r : j < y.1.1.1.1
    · change shine w (plate y z) i j = rectangle y.1.1.1.2 y.1.1.1.1
        (trimCell y.1.1 y.1.2) i j
      rw [rectangle_in _ h r]
      simp only [shine,plate,basic_price,h,r,↓reduceIte,trimCell]
      have t := physical_eq q.good ((Nat.succ_lt_succ h).trans_le q.rows)
        ((Nat.succ_lt_succ r).trans_le q.cols)
      rw [t]
      by_cases k : y.1.2 i + y.1.2 j = 0
      · exact (ite_eq_left k).trans ((q.entry i h j r k).trans (ite_eq_left k).symm)
      · exact (ite_eq_right k).trans (ite_eq_right k).symm
    · simp [shine,plate,h,r,litData,trim,rectangle,tab]
  · simp [shine,plate,h,litData,trim,rectangle,tab]

theorem Drawn.project {a : Tariff F} {b : Mem ℤ} (q : Drawn w y z)
    (h : y.1.1.1.2 ≤ y.1.1.1.1)
    (g : ∀ i < y.1.1.1.1, assessed a b i = y.1.2 i) :
    shine w ((z,a),y.1.1.1,b,y.1.1.2.1) = (litData y).2.2.1 := by
  rw [← q.exact]
  funext i j
  by_cases e : i < y.1.1.1.2
  · by_cases f : j < y.1.1.1.1
    · simp only [shine,plate,e,f,↓reduceIte,basic_price,g i (e.trans_le h),g j f]
      rfl
    simp [shine,plate,f]
  simp [shine,plate,e]

omit [DecidableEq F] in
theorem drawn_of_picture {B : Grid F} (q : Stored z w) (h : Online.Picture z B)
    (u : y.1.1.1.2 + 1 ≤ z.1.1) (v : y.1.1.1.1 + 1 ≤ z.1.2)
    (e : ∀ i < y.1.1.1.2, ∀ j < y.1.1.1.1, y.1.2 i + y.1.2 j = 0 →
      (if y.1.1.2.1 i = y.1.1.2.1 j then 0 else B (i+1) (j+1)) = y.1.1.2.2.1 i j) : Drawn w y z :=
  ⟨q,u,v,fun i a j b s =>
    (congrArg (fun v => if y.1.1.2.1 i = y.1.1.2.1 j then 0 else v)
      (h _ ((Nat.succ_lt_succ a).trans_le u) _ ((Nat.succ_lt_succ b).trans_le v))).trans
        (e i a j b s)⟩

end Scope

end NR53
