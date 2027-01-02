import NR15.Flag.VaultRoot
import NR15.Flag.VaultPay

/-! Transport the physical root form through the compiled
columns of selected components. Unselected components keep
their original axes. The same code handles a full terminal
bank and a large-component bank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Atlas
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Vault Echo
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

abbrev Frame (F : Type) := (Shelf F × ℕ × ℕ × ℕ) × Mem Bool
def panel (x : Frame F) := x.1.1.1
def depth (x : Frame F) := x.1.2.2.2
def width (x : Frame F) := x.1.2.1
def rows (x : Frame F) := x.1.2.2.1
def p (x : Frame F) (u : Bool) := (width x,rows x,u)
def sheet (x : Frame F) (u : Bool) (Y : Grid F) : Echo.Cascade F :=
  ((p x u,(panel x,depth x),Y),x.1.1.2.2.2)
def apply (x : Frame F) (u : Bool) (Y : Grid F) :=
  let Z := Echo.reply (sheet x u Y)
  rectangle (D (p x u)) (W (p x u)) (fun k j => if x.2 j then Z k j else Y k j)
def raw (x : Frame F) (i j : ℕ) :=
  if i = rows x then (Fold.Panel.cabinet (panel x)).1.1.1.1.2.2.2 j
  else if boss (panel x) i = boss (panel x) j then 0
  else Fold.edgeAt (rows x) (Fold.Panel.contacts (panel x)) i j
def initial (x : Frame F) :=
  rectangle (D (p x false)) (width x) (raw x)
def single (x : Frame F) := apply x false (initial x)
def trial (x : Frame F) := single x (rows x)
def transpose (x : Frame F) :=
  let A := single x
  rectangle (D (p x true)) (rows x) (fun i j => A j i)
def pairs (x : Frame F) := apply x true (Atlas.transpose x)
def square (N R : ℕ) (Y : Grid F) :=
  let A := Numerical.block (Palette.series N) (Palette.series R) (fun _ _ => 0) Y
  Numerical.block (Palette.series R) (Palette.series N) A (fun i j => 0 - Y j i)
def joined (x : Frame F) := square (width x) (rows x) (pairs x)

end NR15.Flag.Ordered.Bottom.Pass.Atlas
