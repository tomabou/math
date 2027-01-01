import FastLDMI.Execution.ScalarBound.Loop
import FastLDMI.ScalingPrograms

/-! # The arithmetic safety assertion composes on the actual intermediate values -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

def Safe (m b : Nat) {f : A → B} (p : Code f) (x : A) :=
  clean m b (eval p x).log

namespace Safe
variable {f : A → B} {g : A → C} {p : Code f} {q : Code g} {x : A}

theorem pair (u : Safe m b p x) (v : Safe m b q x) :
    Safe m b (.pair p q) x :=
  append.mpr ⟨append.mpr ⟨u,v⟩,cons.mpr ⟨trivial,cons.mpr ⟨trivial,empty⟩⟩⟩

theorem seq {h : B → C} {r : Code h} (u : Safe m b p x) (w : Safe m b r (f x)) :
    Safe m b (.seq p r) x := by
  rw [← (eval_spec p x).1] at w
  exact append.mpr ⟨append.mpr ⟨u,cons.mpr ⟨trivial,empty⟩⟩,w⟩

theorem bind {h : A × B → C} {r : Code h} (u : Safe m b p x)
    (w : Safe m b r (x,f x)) : Safe m b (.bind p r) x := by
  rw [← (eval_spec p x).1] at w
  exact append.mpr ⟨append.mpr ⟨u,cons.mpr ⟨trivial,cons.mpr ⟨trivial,cons.mpr
    ⟨trivial,empty⟩⟩⟩⟩,w⟩

theorem cond {c : A → Bool} {d : Code c} {h : A → B} {r : Code h}
    (u : Safe m b d x) (v : Safe m b p x) (w : Safe m b r x) :
    Safe m b (.cond d p r) x := by
  rw [Safe,eval,append]
  refine ⟨append.mpr ⟨u,cons.mpr ⟨trivial,empty⟩⟩,?_⟩
  split
  · exact v
  · exact w

theorem table {k : A × Fin m → B} {a : Code k} (u : ∀ i, Safe m b a (x,i)) :
    Safe m b (.table m a) x := loop_tab (p:=fun i => eval a (x,i)) u

theorem all {k : A × Fin m → Bool} {a : Code k} (u : ∀ i, Safe m b a (x,i)) :
    Safe m b (.all m a) x := loop_all (p:=fun i => eval a (x,i)) u

end Safe

end FastLDMI.Scaling.ScalarBound

