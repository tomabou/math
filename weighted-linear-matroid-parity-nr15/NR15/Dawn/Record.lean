import NR15.Dawn.Route
import NR15.Run.Guard
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


abbrev Pack (F : Type) := (Cabinet F × Mem Bool) × Mem ℕ

def reduce (z : Cabinet F) (a : Mem ℕ) :=
  tab 0 (printed z).1.1 (fun i => min (a i) (z.2 i).2.1)

def recorded (l : List (Cabinet F)) (a : Mem ℕ) : Mem ℕ :=
  l.foldl (fun a z => reduce z a) a

def next (p : Pack F) : Pack F :=
  ((hopBack p.1.1,p.1.2),reduce p.1.1 p.2)

def openingWork (z : Cabinet F) :=
  ∑ i : Fin (printed z).1.1, if i.val < (printed z).1.2 ∧ ((climb z).2 i.val).1 = true
    then (printed z).1.1 else 0

def Justified (z : Cabinet F) : Prop :=
  ∃ (n : ℕ) (U H : Type) (_ : Fintype U) (_ : Fintype H)
    (B : Family F (Fin n) U) (A : Hubs B H) (P : H → FamilyOut F (Fin n)), Nonempty (Look A z P)

def fee (z : Cabinet F) (f : Mem Bool) :=
  Tide.price z f + Tide.price (hopBack z) f + openingWork z

def toll (f : Mem Bool) (l : List (Cabinet F)) := (l.map fun z => fee z f).sum

def Step : Run.Row (Pack F) (Pack F) := fun p p' t =>
  p' = next p ∧ t = fee p.1.1 p.1.2 ∧ 0 < leftTime p.1.1 ∧
    Tide.Valid p.1.1 p.1.2 ∧ Tide.Safe (hopBack p.1.1).1.1.1.1 p.1.2 ∧ Justified p.1.1

def more (p : Pack F) := decide (0 < leftTime p.1.1)

theorem fixed_more : Fixed F (more (F:=F)) := by unfold more leftTime; circuit

theorem rate (z : Cabinet F) (f : Mem Bool) : (printed z).1.1 + 1 ≤ Tide.price z f :=
  le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem base (z : Cabinet F) (f : Mem Bool) : (printed z).1.1 + 1 ≤ fee z f :=
  (rate z f).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem charge {p p' : Pack F} {t : ℝ} (u : Step p p' t) : more p = true ∧ 1 ≤ t := by
  rw [u.2.1]
  exact ⟨decide_eq_true u.2.2.1, Nat.one_le_cast.mpr ((Nat.succ_pos _).trans_le (base _ _))⟩

theorem pay_step : Run.Bill F (Step (F:=F)) := by
  apply Run.Bill.uniform
  intro J a b T h
  have k : Budget T := fun i => (charge (h i)).2
  have x := Paid.input (F:=F) (T:=T) (a:=a)
  have t := x.fst.seq (Tide.pay_hop (fun i => (a i).1.1)
    (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2.1)
    (fun i => by rw [(h i).2.1]; exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    (fun i => by rw [(h i).2.1]; exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))))
  have r := Fixed.var (F:=F) (X:=Pack F)
  have s := Fixed.var (F:=F) (X:=Pack F × ℕ)
  have q := r.fst.fst.fst.fst.fst.fst.fst.fst.payTab (Fixed.num 0)
    (Run.smaller (s.fst.snd.get s.snd) (s.fst.fst.fst.snd.get s.snd).snd.fst) a k
    (fun i => by rw [(h i).2.1]; exact Nat.cast_le.mpr ((Nat.le_succ _).trans (base _ _)))
  exact ((t.pair x.fst.snd).pair q).congr fun i => (h i).1.symm


end NR15.Dawn
