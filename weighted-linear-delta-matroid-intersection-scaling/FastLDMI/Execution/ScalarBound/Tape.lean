import FastLDMI.Execution.ScalarBound.Blocks
import FastLDMI.Audit.Whole.Tape

/-! # Looking up a signed operation on a mixed reduction tape -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m}

def protects (b : Nat) (l : Whole.Tape P) :=
  ∀ z, Whole.Event.scaling z ∈ l → bounded b z

theorem protects.both {l r : Whole.Tape P} (u : protects b l) (v : protects b r) :
    protects b (l ++ r) := by
  intro z e
  exact (List.mem_append.mp e).elim (u z) (v z)

theorem protects.inner {l : Log P} (h : guarded b l) :
    protects b (Whole.inner l) := by
  intro z e
  obtain ⟨a,u,v⟩ := List.mem_map.mp e
  exact Whole.Event.scaling.inj v ▸ h a u

theorem protects.shell (l : List LDMI.Event) : protects b (Whole.shell P l) := by
  intro z e
  obtain ⟨_,_,v⟩ := List.mem_map.mp e
  cases v

theorem protects.join {l : Whole.Tape P} (h : protects b l) (a c : List LDMI.Event) :
    protects b (Whole.join a l c) :=
  ((((shell a).both (shell _)).both h).both (shell _)).both (shell c)

end FastLDMI.Scaling.ScalarBound

