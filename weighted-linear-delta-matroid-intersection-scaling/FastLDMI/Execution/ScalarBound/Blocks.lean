import FastLDMI.Execution.ScalarBound.Code
import FastLDMI.Audit.DigitSteps.Correct

/-! # Bounds on arguments to calls as well as primitive operands -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m}

def within (b : Nat) (a : Arg X m) :=
  small b a.2.1 ∧ ∀ i, small b (a.2.2 i)

def bounded (b : Nat) : Block P → Prop
  | .unit o => permits m b o
  | .first a _ _ _ => within b a
  | .next a _ _ _ => within b a.1

def guarded (b : Nat) (l : Log P) := ∀ u ∈ l, bounded b u

namespace guarded

theorem join {l r : Log P} (a : guarded b l) (h : guarded b r) :
    guarded b (l ++ r) := by
  intro o e
  exact (List.mem_append.mp e).elim (a o) (h o)

theorem one {z : Block P} (d : bounded b z) : guarded b [z] := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact d

theorem pair {x y : Block P} (s : bounded b x) (t : bounded b y) :
    guarded b [x,y] := join (one s) (one t)

theorem localOps {l : List Op} (h : clean m b l) : guarded b (embed P l) := by
  intro z e
  obtain ⟨o,p,rfl⟩ := List.mem_map.mp e
  exact h o p

theorem guard {f : A → Bool} {c : Code f} {x : A} (h : Safe m b c x) :
    guarded b (guardLog P c x) :=
  (localOps h).join (one trivial)

end guarded

end FastLDMI.Scaling.ScalarBound

