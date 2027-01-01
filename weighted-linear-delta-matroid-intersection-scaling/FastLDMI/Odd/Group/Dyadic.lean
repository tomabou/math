import FastLDMI.Odd.Charges
import FastLDMI.TimeSplit.Permutation

/-!
# Grouping laminar requests by dyadic sizes

No logarithm is evaluated as a primitive. A doubling loop runs
once per request and has a linear bound in the physical dimension.
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}

open Scaling

structure Level where
  band : ℕ
  top : ℕ

def advance (c : ℕ) : ℕ → Result Level
  | 0 => ⟨⟨0,1⟩,1+1+2⟩
  | k+1 =>
    let u := advance c k
    ⟨if u.value.top ≤ c then ⟨u.value.band+1,2*u.value.top⟩ else u.value,
      1+1+1+u.cost+2+1+1+1+1+1+2⟩

theorem advance_cost (c k : ℕ) : (advance c k).cost = 4+12*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [advance]; simp only [ih]; omega

structure Partial (c k : ℕ) (u : Level) : Prop where
  eq : u.top = 2^u.band
  low : u.top ≤ 2*c ∨ u.band = 0
  high : c < u.top ∨ u.band = k

theorem advance_valid (c k : ℕ) : Partial c k (advance c k).value := by
  induction k with
  | zero => exact ⟨rfl,.inr rfl,.inr rfl⟩
  | succ k ih =>
    rw [advance]
    dsimp only
    split
    · rename_i w
      have t := ih.high.resolve_left (not_lt.mpr w)
      refine ⟨?_,.inl (Nat.mul_le_mul_left _ w),.inr (congrArg Nat.succ t)⟩
      simp only [pow_succ,ih.eq,mul_comm]
    · rename_i w
      exact ⟨ih.eq,ih.low,.inl (lt_of_not_ge w)⟩

def level (c d : ℕ) := (advance c (d+1)).value

structure At (c d : ℕ) (u : Level) : Prop where
  eq : u.top = 2^u.band
  high : c < 2^u.band
  low : 2^u.band ≤ 2*c ∨ u.band = 0
  small : u.band ≤ bits d

theorem level_ok {c : ℕ} (h : c ≤ d) : At c d (level c d) := by
  obtain ⟨e,l,t⟩ := advance_valid c (d+1)
  rw [e] at t l
  refine ⟨e,?_,l,?_⟩
  · rcases t with y|y
    · exact y
    unfold level
    rw [y]
    exact h.trans_lt ((Nat.lt_succ_self _).trans (Nat.lt_two_pow_self))
  · unfold level
    rcases l with y|y
    · by_contra! n
      have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits d + 1 ≤ _ from n)
      rw [pow_succ] at a
      have := bits_cover d
      omega
    · omega

end
end FastLDMI.Odd.Group
