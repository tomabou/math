import NR15.Roll.Fence
import NR15.Matrix.Tiles
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}


/-- Ghost recurrence. Only its finite arrays are ever generated. -/
def state (p : Mem ℕ) (A X : Grid F) :=
  scan X (fun t Z i j => Z i j + A t i * Z (p t) j)

def unitRow (F : Type) [Field F] (t h : ℕ) : F := if h = t then 1 else 0

def gathered (l s : ℕ) (p : Mem ℕ) (X : Grid F) :=
  rectangle s l (fun t j => X (p t) j)

def vector (s t : ℕ) (p : Mem ℕ) (V : Grid F) :=
  tab 0 s (fun h => V (p t) h + unitRow F t h)

def record (r s t : ℕ) (p : Mem ℕ) (A : Grid F) (z : Grid F × Grid F) :=
  let x := vector s t p z.1
  (rectangle r s (fun i h => z.1 i h + A t i * x h),store z.2 t x)

def history (r s : ℕ) (p : Mem ℕ) (A : Grid F) :=
  scan ((fun _ _ => 0 : Grid F),(fun _ _ => 0 : Grid F)) (fun t => record r s t p A)

def selectRows (s : ℕ) (D : Directory) (T : Grid F) :=
  rectangle (count D) s (fun i h => T (row D i) h)

def exactRows (r l s : ℕ) (p : Mem ℕ) (A X : Grid F) (D : Directory) :=
  Rect.multiply (selectRows s D (history r s p A s).2)
    (gathered l s p X) (count D) s l

def cheapStep (r l : ℕ) (p : Mem ℕ) (A : Grid F) (D : Directory) (t : ℕ) (Y : Grid F) :=
  if mask D t then Y else
    place (live r (A t)) Y (fun i => tab 0 l (fun j => Y i j + A t i * Y (p t) j))

def cheap (r l : ℕ) (p : Mem ℕ) (A X : Grid F) (D : Directory) :=
  scan X (cheapStep r l p A D)

def rankStep (r : ℕ) (p : Mem ℕ) (A : Grid F) (D : Directory) (t : ℕ) (V : Grid F) :=
  rectangle r (count D) (fun i h => V i h + A t i *
    (if mask D t then unitRow F (whereIs D t) h else V (p t) h))

def rank (r : ℕ) (p : Mem ℕ) (A : Grid F) (D : Directory) :=
  scan (fun _ _ => 0 : Grid F) (rankStep r p A D)

def corrected (r l s : ℕ) (p : Mem ℕ) (A X : Grid F) (D : Directory) :=
  let B := exactRows r l s p A X D
  let Y := cheap r l p A X D s
  let E := Rect.multiply (rank r p A D s) B r (count D) l
  rectangle r l (fun i j => Y i j + E i j)


end NR15.Exception.Kernel
