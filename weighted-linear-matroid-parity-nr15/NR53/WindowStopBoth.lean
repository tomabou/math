import NR53.WindowReader
import NR53.RestitchResumed

/-! Prepare a copy for the full-width probe. The same time limit is used by the guard and its successful continuation. -/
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

section
open Events (answer horizon)

def farTest (x : Job F) := Events.trial x (horizon x)

def farData (x : Job F) (v : RankedGrid F) (K N s : ℕ) :=
  Extra.test (farTest x) (axes x.2) K N s v (4*horizon x)

theorem pay_far (X : I → Job F) (V : I → RankedGrid F) (K₁ N₁ s₁ : I → ℕ) :
    Paid F (fun i => session (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
      (fun i => farData (X i) (V i) (K₁ i) (N₁ i) (s₁ i)) (fun i => work (X i)) := by
  let a := fun i => session (X i) (V i) (K₁ i) (N₁ i) (s₁ i)
  have x := Paid.input (a:=a) (F:=F) (T:=fun i => work (X i))
  have m := x.fst.seq (Events.paid_horizon (fun i => parts (X i)))
  have y := (x.fst.pair m).seq (paid_data X (fun i => horizon (X i)))
  have n := x.fst.snd.fst.fst.fst.fst.fst
  have k := x.snd.fst.pair (n.pair x.snd.snd.fst)
  exact (k.pair (y.fst.pair x.snd.snd.snd)).pair y.snd

/-! Use the single extreme test to choose all site widths and prepare the actual move. -/

end

end Window

end NR53.Branched
