import FastLDMI.Execution.Control.Round

/-! The doubling counter tests at most twice the input extent, and only increments the length on a successful test. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Numeric.Dynamic.Margin

theorem counter_safe (p : 0 < n) (hn : 2*n ≤ b) :
    Safe b (counterCode n) n := by
  apply Safe.forward (ok:=fun z : ℕ × ℕ => 0 < z.1 ∧ z.2 ≤ z.1 ∧ z.1 ≤ n)
    (by omega) ((Safe.low (by omega)).pair (Safe.low (by omega))) ⟨by decide,le_rfl,p⟩
  intro y i hy
  let twice := Prog.times (Prog.low 2) (Prog.right (A:=ℕ × Fin n) (B:=ℕ × ℕ)).fst
  have a : Safe b twice ((n,i),y) :=
    (Safe.low (by omega)).times Safe.right.fst (by omega)
      (show y.1 ≤ b by omega) (show 2*y.1 ≤ b by omega)
  constructor
  · apply Safe.branch
    · exact a.le Safe.left.fst (show 2*y.1 ≤ b by omega) (show n ≤ b by omega)
    · intro h
      change 2*y.1 ≤ n at h
      exact a.pair (Safe.right.snd.plus (Safe.low (by omega)) (show y.2+1 ≤ b by omega))
    · exact fun _ => Safe.right
  · simp only
    split
    · simp only
      omega
    exact hy

end FastLDMI.Steps.Arithmetic
