import NR15.Arch.Deliver
import NR15.Contact.MovePay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Arch

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix NR15.Contact
open NR53.Repair NR53.Repair.Actual.Forest
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l d : ℕ}
  {A C V U : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {Z Y : Set (Fin n)} 
  {e : Fin m ↪ Fin n} {s : Fin n → Bool}

open NR15.Flag
variable {ι : Type*} {δ : ℝ}
abbrev Seat (F : Type) := (Parcel F × ℕ) × ℕ

theorem fixed_point : Fixed F (fun x : Seat F => point x.1.1 x.1.2 x.2) := by
  have a := Fixed.var (F:=F) (X:=Seat F)
  have v := a.fst.fst
  have c := v.snd.snd.fst
  have g := v.snd.snd.snd
  exact (c.get a.fst.snd).isZero.by_test ((c.get a.snd).isZero.by_test
    (Flip.fixed_cell v.fst (g.get a.fst.snd) (g.get a.snd)) (.lit 0)) (.lit 0)

theorem fixed_mirror : Fixed F (fun x : Seat F => mirror x.1.1 x.1.2 x.2) := by
  have a := Fixed.var (F:=F) (X:=Seat F)
  have v := a.fst.fst
  have c := v.snd.snd.fst
  have g := v.snd.snd.snd
  exact (c.get a.snd).isZero.by_test ((c.get a.fst.snd).isZero.by_test
    (Flip.fixed_cell v.fst (g.get a.snd) (g.get a.fst.snd)) (.lit 0)) (.lit 0)

structure Limits (x : Flip.Request F) (a : Move F) (h g : ℕ) : Prop where
  pos : 0 < h
  size : 0 < x.1.1
  enough : Flip.height (Flip.build x) ≤ x.1.1
  tall : Flip.height (Flip.build x) ≤ h*h
  flips : h + (Flip.build x).2.1.1 ≤ g
  width : a.1.1 ≤ x.1.1
  rank : a.1.2 ≤ h*h

namespace Limits
variable {x : Flip.Request F} {a : Move F} {h g : ℕ}
variable (q : Limits x a h g) (posδ : 0 < δ)
include q posδ

theorem base : (h:ℝ)*h*x.1.1 ≤ Panel.fee δ h g x.1.1 := by
  have l : (h:ℝ) ≤ g := Nat.cast_le.mpr ((Nat.le_add_right _ _).trans q.flips)
  have t : (1:ℝ) ≤ (h:ℝ)^δ := Real.one_le_rpow (Nat.one_le_cast.mpr q.pos) posδ.le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (by positivity))
    (by positivity : 0 ≤ (x.1.1:ℝ))).trans (le_mul_of_one_le_right (by positivity) t)

theorem length : (x.1.1:ℝ) ≤ Panel.fee δ h g x.1.1 :=
  le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr q.pos) (Nat.one_le_cast.mpr q.pos))) (q.base posδ)

theorem entry :
    let T := Panel.fee δ h g x.1.1
    (a.1.2:ℝ) ≤ T ∧ (a.1.1:ℝ) ≤ T ∧ (a.1.2:ℝ)*a.1.1 ≤ T := by
  have v : (a.1.2:ℝ) ≤ (h:ℝ)*h := by exact_mod_cast q.rank
  have u : (a.1.2:ℝ)*x.1.1 ≤ _ :=
    (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg _)).trans (q.base posδ)
  exact ⟨(le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr q.size)).trans u,
    (Nat.cast_le.mpr q.width).trans (q.length posδ),
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr q.width) (by positivity)).trans u⟩

end Limits


end NR15.Arch
