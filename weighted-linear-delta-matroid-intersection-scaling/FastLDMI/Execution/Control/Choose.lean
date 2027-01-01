import FastLDMI.Execution.Control.Seek

/-! A bank choice performs exactly two powers and a threshold search. Its field-independent argument bound is polynomial of fixed degree twice the bank precision. -/

namespace FastLDMI.Steps.Arithmetic
open MM
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x : ℕ}

def chooseRun (r N k : ℕ) : Calc (Fin (r+1)) :=
  let a := powerRun k (2*r)
  let c := powerRun N r
  let z := seekRun r a.value c.value N
  ⟨z.value,[(.load,[k]),(.load,[N]),(.load,[r]),(.arithmetic,[2,r,2*r])] ++ a.record ++
    [(.store,[a.value])] ++ c.record ++ [(.store,[c.value])] ++ z.record⟩

theorem choose_agrees (r N k : ℕ) : (chooseRun r N k).Agrees (Bank.choose r N k) := by
  simp only [Calc.Agrees,chooseRun,Bank.choose,(power_agrees _ _).1,
    (power_agrees _ _).2,List.length_append,List.length_cons,List.length_nil,
    (seek_agrees _ _ _ _).1,(seek_agrees _ _ _ _).2]
  exact ⟨trivial,trivial⟩

theorem choose_within (p : 0 < N) (q : k ≤ N) (u : 0 < r) :
    Within (2*r + N^(2*r)) (chooseRun r N k).record := by
  let b := 2*r + N^(2*r)
  have c : N^(2*r) ≤ b := Nat.le_add_left _ _
  have d : N ≤ b := (Nat.le_self_pow (by omega : 2*r ≠ 0) _).trans c
  have e : 2*r ≤ b := Nat.le_add_right _ _
  have a : (powerRun k (2*r)).value ≤ b := by
    rw [power_value]
    exact (Nat.pow_le_pow_left q _).trans c
  have f : (powerRun N r).value ≤ b := by
    rw [power_value]
    exact (Nat.pow_le_pow_right p (by omega : r ≤ 2*r)).trans c
  change Within b _
  simp only [chooseRun,within_join]
  refine ⟨⟨⟨⟨⟨?_,power_within p q le_rfl e c⟩,?_⟩,
    power_within p le_rfl (by omega) e c⟩,?_⟩,seek_within p (by omega) a d ?_⟩
  · simp [Within];omega
  · simpa [Within] using a
  · simpa [Within] using f
  · rw [power_value,← pow_add,← two_mul];exact c

end FastLDMI.Steps.Arithmetic
