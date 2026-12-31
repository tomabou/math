import NR53.ArchiveInstall

/-! For a full restart each axis uses at most one timestamp and one coefficient. Only an actual push emits the corresponding segment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}
open Phys.Uncut EchoCheck Pulse.Journal
variable {x y : Cabinet F} {d₁ : MapData F} {ν : Stream.Stamp}

def length (x : Cabinet F) := x.1.1.1.1.1.1
def flags (x : Cabinet F) := wideAt (contact x)

end NR53.Front.Archive
