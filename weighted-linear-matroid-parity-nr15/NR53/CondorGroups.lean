import NR53.CondorPins
import NR53.GroupTwo

/-! Check the tagged response of each occupied child in the recovered local set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Groups
open Matrix Finset Force Skew Skew.Hubs Wedge Wedge.Recover Substitute Substitute.Pool
open Pins
variable {F H U : Type} [Field F] [DecidableEq F] {N p : ℕ} {x : Deck}
  {D : Family F (Fin N) U} {R : Hubs D H} {S : Set H} {T : Finset U}
  {P s : Fin N → ℤ} {Q : H → Tagged F (Fin N) (Fin p)}
  {z d : Fin N → F} {E : Grid F}
  {X Y : Pool F} {g f : Child F IDs} {o : Results F IDs}
variable [Fintype U] {m : Grid F} {pin : Fin N}
  {A : Form F (Fin N → F)} {b : Fin N → F}

def setClaim (R : Hubs D H) (S : Set H) (d : Fin N → F) (pin : Fin N) (b : Fin N → F)
    (A : Form F (Fin N → F)) (Q : H → Tagged F (Fin N) (Fin p)) (z : Fin N → F)
    (v : Labels.Return F) :=
  Shot (onSet R S d pin b A Q (chosen p v.2.2)) pin z v.1 (atN N v.2.1)

theorem Typed.set_job (a : Typed x R S P s) (l : x.1 = N+2)
    (t : Wedge.confined R S T)
    (u : (R.inputRow d).success z T)
    (v : ∀ i, x.used (idAt i) = true ↔ i ∈ Force.actual (Set.range (R.port T)))
    (f : RegionFit x R S (Force.build D.B d z) m)
    (zero : z pin = 0)
    (blank : ∀ j, j ∈ S → Q j ∅ 0 0 1 1) :
    Pins.Job x (targets R T P s Q) (tips R T) m p pin.val (setClaim R S d pin b A Q z) := by
  classical
  have h := a.two (Q:=Q) l t u v f
  have g : Function.Injective (R.port T) := u.inj
  refine h.set_job (R:=R) (tag:=fun i : ↥T => R.tag i) (Q:=Q) (A:=A) (b:=b) ?_
    (distinct_tag g) (fun i => t i i.property) zero (fun _ _ => rfl) (fun _ => id)
  intro i
  have e : chosen p Substitute.Pool.noneChosen = ∅ := by ext; simp [Substitute.Pool.noneChosen]
  change Q _ (chosen p Substitute.Pool.noneChosen) 0 0 1 1
  rw [e]
  exact blank _ (t _ i.property)

end NR53.Recovery.Groups
