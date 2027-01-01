import FastLDMI.Execution.Control.Use
import FastLDMI.MM.Bank

/-! Counted, annotated execution of the multiplication-bank power loop. All intermediate values and loop counters are bounded, including at zero base. -/

namespace FastLDMI.Steps.Arithmetic
open MM
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x : ℕ}

structure Calc (A : Type) where
  value : A
  record : Sheet

def Calc.Agrees (z : Calc A) (y : Result A) :=
  z.value = y.value ∧ z.record.length = y.cost

def powerRun (x : ℕ) : ℕ → Calc ℕ
  | 0 => ⟨1,[(.load,[0]),(.branch,[]),(.literal,[1])]⟩
  | t+1 =>
    let y := powerRun x t
    ⟨x*y.value,[(.load,[t+1]),(.branch,[]),(.arithmetic,[t+1,t]),(.jump,[])] ++
      y.record ++ [(.store,[y.value]),(.arithmetic,[x,y.value,x*y.value])]⟩

theorem power_agrees (x d : ℕ) : (powerRun x d).Agrees (Bank.repeated x d) := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    simp only [Calc.Agrees,powerRun,Bank.repeated,List.length_append,List.length_cons,
      List.length_nil,ih.1,ih.2]
    exact ⟨trivial,trivial⟩

theorem power_value (x d : ℕ) : (powerRun x d).value = x^d := by
  rw [(power_agrees x d).1,Bank.repeated_eq]

theorem power_within (q : 0 < N) (p : x ≤ N) (j : d ≤ D) (m : D ≤ b) (v : N^D ≤ b) :
    Within b (powerRun x d).record := by
  have z : 0 < b := lt_of_lt_of_le (by positivity) v
  induction d with
  | zero => simp [powerRun,Within]; omega
  | succ d ih =>
    have a : N ≤ b := (Nat.le_self_pow (by omega : D ≠ 0) _).trans v
    have f : x^d ≤ b :=
      (Nat.pow_le_pow_left p d).trans ((Nat.pow_le_pow_right q (by omega : d ≤ D)).trans v)
    have g : x*x^d ≤ b := by
      rw [← pow_succ']
      exact (Nat.pow_le_pow_left p _).trans ((Nat.pow_le_pow_right q j).trans v)
    rw [powerRun]
    refine within_join.mpr ⟨within_join.mpr ⟨?_,ih (by omega)⟩,?_⟩
    all_goals simp [Within,power_value];omega

end FastLDMI.Steps.Arithmetic
