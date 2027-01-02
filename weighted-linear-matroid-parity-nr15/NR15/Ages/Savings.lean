import NR15.Ages.Mismatch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

open NR15.Boundary NR15.Ride
local notation "R" => radius t
local notation "A" => t.array.matrix
variable {U : t.Snapshot} {H K : Selection t.pairs} {b : Port.Book F}

theorem Age.valid (y : Age t n f i V X) : V.valid A t.charge := by
  obtain ⟨_,_,_,_,_,_,_,_,_,z,_⟩ := y
  exact z.valid

theorem Age.marks (y : Age t n f i V X) :
    V.marks.card ≤ 15000*(R*R)*logFactor t.rows := by
  obtain ⟨_,_,_,_,_,_,_,_,x,e,_⟩ := y
  obtain ⟨_,p⟩ := x.past
  have z := chain p e.ledger.history.prefix
  have w := (z.w6 t.full t.gap rfl t.vertices).1
  have m := z.account.marks
  erw [show t.first.marks.card = 0 from rfl] at m
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15000 (radius_bound t).1))
  exact le_trans (le_trans (Nat.le_add_right _ _) (le_of_eq m.symm)) (by rw [zero_add];exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans w))

def stored (t : Stage F) (V : t.Snapshot) (X : Selection t.pairs) :=
  V.live.card * distance X V.marks

def capital (t : Stage F) (n f : ℕ) :=
  50000*(n+1)*(logFactor t.rows+1)*(f+1)

theorem capital_pos (t : Stage F) (n f : ℕ) : 0 < capital t n f := by
  unfold capital
  positivity

theorem principal (t : Stage F) (n f : ℕ) : (n+1)*f ≤ capital t n f := by
  have a : n+1 ≤ 50000*(n+1)*(logFactor t.rows + 1) :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 50000)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact Nat.mul_le_mul a (Nat.le_succ _)

theorem Age.savings (e : Age t n 1 i V X) (f : ℕ) :
    stored t V V.chosen ≤ capital t n f * (R*R*R) := by
  have m := e.marks
  have c := physical_size e.valid (by decide : 0 < 1)
  rw [one_mul] at c
  have d := (distance_le V.chosen V.marks).trans (Nat.add_le_add c m)
  have o : R*R+15000*(R*R)*logFactor t.rows ≤
      50000*(logFactor t.rows+1)*(R*R) := by
    rw [show 50000*(logFactor t.rows+1)*(R*R) =
        50000*(R*R)*logFactor t.rows + 50000*(R*R) by ring]
    simp only [mul_assoc]
    omega
  calc
    stored t V V.chosen ≤ (n+1)*R*(50000*(logFactor t.rows+1)*(R*R)) :=
      Nat.mul_le_mul (e.tiny.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) (d.trans o)
    _ = 50000*(n+1)*(logFactor t.rows+1)*(R*R*R) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))


end NR15.Ages
