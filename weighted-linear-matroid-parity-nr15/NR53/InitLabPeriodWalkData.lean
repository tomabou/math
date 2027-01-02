import NR53.InitLabPeriodServedSmall
import NR53.InitLabPeriodPayLayout
import NR53.PreimageNames

/-! The level scan uses the saved mass and book for small subtrees. One position of the next chunk is reserved for each axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}

abbrev Stock (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) ×
  (Mem Bool × Mem ℕ × Mem Bool × Mem ℕ) × Packing.IndexStack F
abbrev LayerData (F : Type) := Mem ℕ × Mem ℤ × Mem (Pile F)
abbrev WalkData (F : Type) := Stock F × ℕ × LayerData F

namespace WalkData
variable (z : WalkData F)

def size := z.1.1.1.1
def originals := z.1.1.1.2
def mass := z.1.1.2.1
def bound := z.1.1.2.2
def limit := z.originals+z.size
def sides := z.1.2.1.1
def marks := z.1.2.1.2.1
def covers := z.1.2.1.2.2.1
def roles := z.1.2.1.2.2.2
def stack := z.1.2.2
def base := z.2.1
def owner := z.2.2.1
def prices := z.2.2.2.1
def piles := z.2.2.2.2
def address (i : ℕ) := z.base + i

def bins := preimages z.owner z.size

def openAt (j : ℕ) :=
  decide (2 < (z.bins j).1) && decide (z.marks j < (z.piles j).2.1)

def other (j : ℕ) :=
  let b := (z.bins j).2
  if b 0 = j then b 1 else b 0

def label (j : ℕ) := z.roles (savedName (z.piles j) j 0)

def link (j : ℕ) : Pointer :=
  if z.openAt j then (true,z.address j,0)
  else if (z.bins j).1 < 3 then (false,z.label j,z.other j)
  else (false,if z.covers j then z.limit else z.limit+1,z.address j)

def references := tab (false,0,0) z.size z.link
def handle (book : Recovery.Book F) (j : ℕ) : Labels.Name (Recovery.Book F) :=
  ((z.bound,z.limit),z.link j,book)

def move (i : ℕ) := z.openAt (z.owner i)
def nextPin (i : ℕ) := if z.move i then (Pile.top (z.piles i)).2.1 else z.owner i
def nextPrice (i : ℕ) :=
  let t := ((z.piles i).1 : ℤ)
  if z.move i then
    if z.owner i = i then z.prices i - t else z.prices i + t
  else z.prices i

def down (i : ℕ) := if z.move i then Pile.pop (z.piles i) else z.piles i

def advance : WalkData F := (z.1,z.base+z.size,tab 0 z.size z.nextPin,
  tab 0 z.size z.nextPrice,tab (blankPile F) z.size z.down)

def mask (j : ℕ) := tab false z.size (fun i => decide (z.owner i = j))
def layout (j : ℕ) : LayoutIn F :=
  ((z.size,j),(z.advance.owner,z.mask j,z.sides),(z.prices,z.piles),z.advance.references)

def closed (j : ℕ) : Recovery.Page F :=
  Gate.entry (z.stack.2.2 0) z.originals
    (if z.covers j then z.bins j else (z.mass,fun _ => 0))
    (z.stack.2.1 j (z.marks j)).head

def writeHere (j : ℕ) := decide (z.owner j = j) && z.openAt j
def page (j : ℕ) := if z.writeHere j then (z.layout j).page else z.closed j

def write (c : Recovery.Book F) :=
  scan c (fun j m => store m (z.address j) (z.page j)) z.size

def step (c : WalkData F × Recovery.Book F) := (c.1.advance,c.1.write c.2)

def build (c : Recovery.Book F) (D : ℕ) :=
  (step^[D] (z,c)).2

end WalkData

end NR53.Branched.Rescan.Period
