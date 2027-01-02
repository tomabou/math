import NR15.Flag.ParcelBank
import NR15.Flag.ParcelPort

/-! A complete numerical level input. Two replay calls build
the banks, then two replay calls provide their starting values. -/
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

abbrev Source (F : Type) := (Site F × ℕ × ℕ × ℕ) × Echo.Book F
def inputAt (M : Fold.Panel F) (ℓ N R n : ℕ) (P : Echo.Book F) : Source F :=
  (((M,ℓ),N,R,n),P)
def arrange (a : Source F) : Root F := (a.1.1,a.1.2.1)
def params (a : Source F) (u : Bool) : Params := (a.1.2.1,a.1.2.2.1,u)
def port (a : Source F) (u : Bool) : Port F :=
  ((a.1.1,build (arrange a)),params a u,a.2)
def bankAt (a : Source F) (u : Bool) := output (port a u)
def again (a : Source F) (u : Bool) : Cascade F :=
  (((params a u),a.1.1,cut (bankAt a u) (W (params a u))),a.2)
def trayAt (a : Source F) (u : Bool) :=
  Sight.tray a.1.1.1 a.1.1.2 u a.1.2.1 a.1.2.2.2 (bankAt a u)
    (Echo.reply (again a u))
def feed (a : Source F) : Wave.Feed F :=
  (a.1,(bankAt a false,bankAt a true),(build (arrange a)).1.2)
def seeds (a : Source F) := (prefill (trayAt a false),prefill (trayAt a true))
def signal (z : Source F × Archive F) : Wave.Call F := ((feed z.1,z.2),seeds z.1)

def Ready (δ : ℝ) (a : Source F) :=
  Bounded (arrange a) a.1.2.2.1 ∧ ∀ u,
    Echo.safe δ (call (port a u)) ∧ Echo.safe δ (again a u) ∧
      effort (trayAt a u) ≤ W (params a u) + quota a.1.2.2.1 + 1
def dueCost (δ : ℝ) (N R ℓ : ℕ) := cost N R + tax δ N R ℓ

end NR15.Flag.Ordered.Bottom.Pass.Parcel
