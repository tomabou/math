import NR53.PrintFile
import NR53.TerminalArchive
import NR53.TerminalBasis

/-! Emit the two-dimensional table and dual arrays directly from the short directory after removing the old private axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Tight
open Matrix Finset Skew Phys Phase
open Phys.Roll hiding Addr cell Format
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
variable {V : Type} {r p : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    {f : Bands.Level.Print.File F} {Z : Table F p f.1 V} {loc : V → Roll.Addr}

abbrev Format (F : Type) := (ℕ × ℕ) × (Mem ℕ × Mem ℕ) × Bands.Level.Print.File F

def atRow (r : ℕ) (m : Mem ℕ × Mem ℕ) (f : Bands.Level.Print.File F) (i : ℕ) : Roll.Addr :=
  if i < r then ordinary (m.2 i) else
  if i < r+f.1 then Bands.Level.Print.arm f (i-r) false else Bands.Level.Print.arm f (i-(r+f.1)) true

def atCol (p : ℕ) (m : Mem ℕ × Mem ℕ) (f : Bands.Level.Print.File F) (k : ℕ) : Roll.Addr :=
  if k/2 < p then ordinary (m.2 (axisId m.1 k)) else Bands.Level.Print.arm f (k/2-p) true
def cell (r p : ℕ) (m : Mem ℕ) (f : Bands.Level.Print.File F) (i k : ℕ) (v : F) : F :=
  let q := if i < r+f.1 then v else 0
  if k/2 < p then if axisId m k < r then unit F i (axisId m k) else q
  else if k%2 = 1 then unit F i (r+f.1+(k/2-p)) else q

def emit (r p : ℕ) (m : Mem ℕ × Mem ℕ) (f : Bands.Level.Print.File F) (i k : ℕ) : F :=
  cell r p m.1 f i k (Bands.Level.Print.value f (atRow r m f i) (atCol p m f k))

def tableOut (r p : ℕ) (m : Mem ℕ × Mem ℕ) (f : Bands.Level.Print.File F) : Grid F :=
  rectangle (r+f.1+f.1) (2*(p+f.1)) (emit r p m f)

def treeOut (r : ℕ) (m : Mem ℕ × Mem ℕ) (f : Bands.Level.Print.File F) : TreeData :=
  let d := r+f.1+f.1
  (f.1,tab 0 d (fun i => -Bands.Level.Print.fee f (atRow r m f i)),
    tab (fun _ => false) f.1 (fun e => tab false d (fun i => Bands.Level.Print.member f e (atRow r m f i))),
    tab 0 f.1 (fun e => Bands.Level.Print.len f e))

def realize (x : Format F) : Bundle F :=
  ((x.1.1,x.1.2,x.2.2.1),tableOut x.1.1 x.1.2 x.2.1 x.2.2,treeOut x.1.1 x.2.1 x.2.2)

structure Reads (m : Mem ℕ × Mem ℕ) (f : Bands.Level.Print.File F) (Z : Table F p f.1 V) (loc : V → Roll.Addr)
    (a : Fin p × Bool ≃ Fin n) : Prop where
  real : ∀ i, loc (Z.names.first i) = ordinary (m.2 (a i).val)
  aux : ∀ e b, loc (Z.names.extra e b) = Bands.Level.Print.arm f e.val b
  toll : ∀ i, Bands.Level.Print.fee f (loc i) = Z.fee i
  size : ∀ e : Fin f.1, Bands.Level.Print.len f e.val = Z.cuts.len e
  part : ∀ e : Fin f.1, ∀ i, Bands.Level.Print.member f e.val (loc i) = true ↔ i ∈ Z.cuts.part e
  data : ∀ i k, Bands.Level.Print.value f (loc i) (loc k) = Z.mat i k

end NR53.Branched.Tight
