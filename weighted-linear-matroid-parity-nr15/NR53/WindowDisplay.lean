import NR53.UncutExtraCost
import NR53.PhysicalArchive
import NR53.UncutEntry
import NR53.BandsSeed

/-! A numerical rectangle at the start of a phase. Its entries inside a component are retained. All dimensions and the source vector are read directly from the depot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}

def axes (z : Depot F) := z.1.1.1.1.1
def rows (z : Depot F) := z.1.1.1.1.2

def Displays (n : ℕ) (z : Depot F) (v : Grid F) : Prop :=
  ∃ A root C M, Uncut A root (piles n (start z 0)) (currentPin n (start z 0))
      (entries n (start z 0)) C M ∧
    Depicts (rows z) C (fun i => z.1.1.1.2.2.2 i.val) v

theorem increase_grid (x : Displays n z v) :
    Displays n (increase z r live b) v := x

end Window

end NR53.Branched
