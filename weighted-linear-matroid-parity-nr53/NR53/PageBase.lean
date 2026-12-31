import NR53.PageMask
import NR53.PageBlock

/-! The physical internal page together with its local, single-record interpretation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
def Board.inner (x : Board) (g : Grid F) (v : Mem ℤ) (u : Bool) (t : ℕ) (l : Mem Pointer) : Page F :=
  ((x.n,t,false),x.panel g u,(x.oldAt true,x.oldAt false),x.booklets v u,x.switches,l)

def view (p : Page F) : Argument F :=
  (((0,0),(true,0,0),fun _ => p),fun _ => 0)

abbrev Board.here (x : Board) (g : Grid F) (v : Mem ℤ) (u : Bool) (t : ℕ) (l : Mem Pointer) :=
  view (x.inner g v u t l)

end NR53.Packing
