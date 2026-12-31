import Rank2.Prime.TwoRoad

/-! Closing the incompatible path by the next vertex gives an induced cycle. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime


namespace Two

variable {V B : Type} {E : V → V → Prop} {S : V → Prop} {x : V → B} {a b c r : V}
    {v : ℕ → V} {n i j : ℕ}

def wrap (r : V) (v : ℕ → V) (i : ℕ) : V := Nat.casesOn i r v

structure Border (E : V → V → Prop) (w : ℕ → V) (n : ℕ) : Prop where
  large : 3 ≤ n
  ends : E (w 0) (w n)
  next : ∀ i < n, E (w i) (w (i+1))
  apart : ∀ i j, i+2 ≤ j → j ≤ n → j+1 ≤ n+i → Apart E (w i) (w j)

set_option maxHeartbeats 60000 in
theorem Minimal.border (h : Minimal E S r x v n) (hs : ¬ S r) (hn : 2 ≤ n) :
    Border E (wrap r v) (n+1) := by
  refine ⟨by omega,h.last,?_,?_⟩
  · rintro (_|i) hi
    · exact h.first
    exact h.next i (by omega)
  rintro (_|i) j hij hj hu
  · cases j with
    | zero => omega
    | succ j =>
      exact ⟨fun e => hs ((show r = v j from e).symm ▸ h.inside j (by omega)),
        h.inner (i := j) (by omega) (by omega)⟩
  cases j with
  | zero => omega
  | succ j => exact h.apart (i := i) (j := j) (by omega) (by omega)

def Separate (n i j : ℕ) :=
  i ≤ n ∧ j ≤ n ∧ (i+2 ≤ j ∨ j+2 ≤ i) ∧ i+1 ≤ n+j ∧ j+1 ≤ n+i

theorem Separate.sym (h : Separate n i j) : Separate n j i :=
  ⟨h.2.1,h.1,Or.symm h.2.2.1,h.2.2.2.2,h.2.2.2.1⟩

end Two

end Rank2.Prime
