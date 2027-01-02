import NR53.CondorPacket
import NR53.FirecrestLive
import NR53.BookJob

/-! The nonzero-direction lemma applies simultaneously to both passes of the substitution program, with their actual returned entries and masks. -/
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

variable [Fintype U] [DecidableEq U]
  {A B : Mem (Space F (Fin N) ↥T)}
  {e : Fin X.n ⊕ Fin X.n ≃ Gates ↥T}

theorem live_slots
    (t : (R.inputRow d).success z T)
    (w : Indispensable (R.inputRow d) z T)
    (u : (targets R T P s Q).internal.Given X Y A B e noneChosen noneChosen g f)
    (v : Pool.Solved X Y E noneChosen noneChosen g f o)
    (m : Display X Y A B (Recover.combined (matrixForm D.form) d z) E) :
    ∀ i, atN N (((targets R T P s Q).internal.returned e o i).2.1) ≠ 0 := by
  let c := targets R T P s Q
  let r := c.internal.returned e o
  have h := Channels.set_test u v m
  have j : ∀ i : ↥T, c.correct i (r i) := u.genuine v
  exact w.live t (m:=c.vec r) (fun _ => rfl)
    (fun i b a => ((j i).support b a).1) h

end NR53.Recovery.Groups
