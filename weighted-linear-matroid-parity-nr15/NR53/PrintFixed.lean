import NR53.PrintFile
import NR53.RollPageCost
import NR53.LevelDirectory

/-! Primitive costs for the address tests and arithmetic shared by the matrix and dual readers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level.Print
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {z : X → Cabinet F} {a : X → Index} {f : X → File F}
  {u v : X → Roll.Addr} {i j e b k l : X → ℕ} {r s : X → Bool}
  {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]
  {A : I → ℝ} {y : I → X}

theorem cost_min (h : Fixed F i) (d : Fixed F j) : Fixed F (fun x => min (i x) (j x)) :=
  ((h.lt d).by_test h d).congr fun _ => by split <;> omega

theorem cost_le (h : Fixed F i) (d : Fixed F j) :
    Fixed F (fun x => decide (i x ≤ j x)) :=
  ((d.lt h).neg).congr fun _ => by rw [Bool.eq_iff_iff];simp

theorem cost_ne (h : Fixed F i) (d : Fixed F j) :
    Fixed F (fun x => decide (i x ≠ j x)) :=
  ((h.eq d).neg).congr fun _ => by simp

theorem cost_and (h : Fixed F (fun x => decide (P x))) (w : Fixed F (fun x => decide (Q x))) :
    Fixed F (fun x => decide (P x ∧ Q x)) :=
  (h.both w).congr fun _ => by simp

theorem cost_pivot (w : Fixed F f) (h : Fixed F i) :
    Fixed F (fun x => pivot (f x) (i x)) := (w.snd.snd.fst.snd.get h).snd.snd.snd

theorem cost_first (w : Fixed F f) (h : Fixed F i) :
    Fixed F (fun x => first (f x) (i x)) := (w.snd.snd.fst.snd.get h).snd.fst

theorem cost_last (w : Fixed F f) (h : Fixed F i) :
    Fixed F (fun x => last (f x) (i x)) := (w.snd.snd.fst.snd.get h).snd.snd.fst

theorem cost_top (w : Fixed F f) (h : Fixed F u) :
    Fixed F (fun x => top (f x) (u x)) :=
  Fixed.by_test (h.fst.eq (.num 0)) ((fixed_depth w.snd.fst h.snd.fst).inc (.num 2))
    (cost_last w (h.fst.dec (.num 1)))

theorem cost_bottom (w : Fixed F f) (h : Fixed F u) :
    Fixed F (fun x => bottom (f x) (u x)) :=
  Fixed.by_test (h.fst.eq (.num 0)) (w.snd.snd.snd.fst.get h.snd.fst).snd.snd
    (w.snd.snd.snd.snd.get (h.fst.dec (.num 1)))

theorem cost_show (w : Fixed F f) (h : Fixed F u) (d : Fixed F i) :
    Fixed F (fun x => decide (showing (f x) (u x) (i x))) :=
  (cost_and (cost_le (cost_bottom w h) d) (d.lt (cost_top w h))).congr fun _ => by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];rfl

theorem cost_arm (w : Fixed F f) (h : Fixed F e) (y : Fixed F r) :
    Fixed F (fun x => arm (f x) (e x) (r x)) := by
  have t := h.inc (.num 1)
  have q := cost_pivot w h
  exact Fixed.by_test (t.eq w.fst) (w.fst.pair ((Fixed.num 0).pair y))
    (t.pair (q.pair (Fixed.by_test (q.lt (fixed_count w.snd.fst)) y y.neg)))

end NR53.Phys.Bands.Level.Print
