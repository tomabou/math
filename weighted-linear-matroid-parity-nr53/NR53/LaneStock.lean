import NR53.LaneRoom
import NR53.NeedleFile
import NR53.WindowReader
import NR53.WindowStopBoth

/-! The changed price vector and the trial register do not alter the old piles, their headers or the pivot count. -/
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
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
open Events (answer horizon)
variable {B : I → ℕ} {N M₀ : ℕ}

structure Stock (x : Job F) (N : ℕ) : Prop where
  clean : ∀ i, Archive.ClearTail (x.2.2 i)
  mass : branches x.2 ≤ 10*N
  ink : ∀ i, Pile.inked (x.2.2 i) ≤ 12*x.1.1.1+2
  depth : ∀ i, (x.2.2 i).2.1 ≤ 10*N

theorem Stock.trial (q : Stock x N) (M : ℕ) :
    Extra.Slim (axes x.2) (Events.trial x M) N := by
  refine ⟨fun i _ => (q.clean i).thin,rfl,?_,fun i _ => q.depth i⟩
  exact q.mass

theorem Stock.commit (q : Stock x N) :
    Extra.Slim (axes x.2) (Events.commit x) N := by
  refine ⟨fun i _ => (q.clean i).thin,rfl,?_,fun i _ => q.depth i⟩
  exact q.mass

end Window

end NR53.Branched
