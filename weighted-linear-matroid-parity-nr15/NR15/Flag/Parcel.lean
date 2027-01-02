import NR15.Flag.EchoRise
import NR15.Flag.PaleSortCost

/-! An address directory for one packed level. The first
directory looks up the unique light owner of an axis. The
second gives the slot for each pale probe row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

abbrev Layout := (ℕ × Mem Wave.Extra) × Mem ℕ × Mem ℕ
abbrev Root (F : Type) := Site F × ℕ

def lists (s : Site F) (j : ℕ) := Fold.Panel.lists s.1 (Sight.slot s j)
def core (s : Site F) (j : ℕ) := (Fold.Panel.cabinet s.1,lists s j)
def schedule (s : Site F) (j : ℕ) := Pale.result (core s j)
def extra (s : Site F) (j : ℕ) := 3*(schedule s j).1
def first (x : Root F) : Layout :=
  ((x.2,fun _ => ((0,fun _ => 0),0)),(fun _ => size x.1),fun _ => size x.1)
def assign (x : Root F) (j : ℕ) (a : Layout) : Layout :=
  let I := schedule x.1 j
  let S := Fold.light (lists x.1 j)
  ((a.1.1 + extra x.1 j,store a.1.2 j (I,a.1.1)),
    scatter S.1 S.2 (fun _ => j) a.2.1,
    scatter (extra x.1 j) (fun k => a.1.1+k) (fun _ => j) a.2.2)
def partialAt (x : Root F) := scan (first x) (assign x)
def build (x : Root F) := partialAt x (size x.1)
def offset (x : Root F) (i : ℕ) := (partialAt x i).1.1

theorem step (x : Root F) (i : ℕ) :
    partialAt x (i+1) = assign x i (partialAt x i) := rfl

theorem advance (x : Root F) (i : ℕ) :
    offset x (i+1) = offset x i + extra x.1 i := rfl

theorem monotone (x : Root F) : Monotone (offset x) :=
  monotone_nat_of_le_succ (fun i => (Nat.le_add_right _ _).trans_eq (advance x i).symm)

theorem base (x : Root F) (i : ℕ) : x.2 ≤ offset x i :=
  monotone x (Nat.zero_le _)

end NR15.Flag.Ordered.Bottom.Pass.Parcel
