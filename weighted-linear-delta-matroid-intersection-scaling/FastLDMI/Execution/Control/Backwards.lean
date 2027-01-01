import FastLDMI.Execution.Control.Primitives
import FastLDMI.Numeric.Code.Arrays

/-! An accumulator may grow by at most a prescribed summand at each remaining step, including a descending scan. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

theorem remaining {key : Fin m → Fin m} {step : ℕ → Fin m → Evaluation ℕ}
    {z : ℕ → Fin m → Sheet} {k : ℕ}
    (size : m ≤ b) (start : a+m*k ≤ b)
    (ok : ∀ y i, y+k ≤ b → Within b (z y i) ∧ (step y i).value ≤ y+k) :
    Within b (loop key step z a) := by
  rw [loop,within_join]
  refine ⟨within_mark _ (by simp [size]),?_⟩
  have bound : a+(List.finRange m).length*k ≤ b := by simpa using start
  clear start
  generalize List.finRange m = l at bound ⊢
  induction l generalizing a with
  | nil => exact within_mark _ (by simp [size])
  | cons i l ih =>
    rw [rows,within_join,within_join,within_join]
    rw [List.length_cons,Nat.succ_mul] at bound
    obtain ⟨u,v⟩ := ok a i (by omega)
    have e := i.isLt
    have f := (key i).isLt
    exact ⟨⟨⟨within_mark _ (by simp;omega),u⟩,within_mark _ (by simp;omega)⟩,ih (by omega)⟩

namespace Safe
variable {x : A}

theorem accumulate {f : A → ℕ} {g : (A × Fin m) × ℕ → ℕ}
    {p : Prog f} {q : Prog g} {k : ℕ} (size : m ≤ b)
    (u : Safe b p x) (a : f x + m*k ≤ b)
    (h : ∀ y i, y+k ≤ b → Safe b q ((x,i),y) ∧ g ((x,i),y) ≤ y+k) :
    Safe b (Prog.backward m p q) x := by
  apply within_join.mpr
  refine ⟨u,remaining (k:=k) size ?_ ?_⟩
  · rw [(number_exact p.code x).1]
    exact a
  · intro y i hq
    rw [(number_exact q.code ((x,i.rev),y)).1]
    exact h y i.rev hq

theorem member {s : A → Mask m} {e : A → Fin m} {p : Prog s} {q : Prog e}
    (u : Safe b p x) (v : Safe b q x) (size : m ≤ b) :
    Safe b (p.member q) x :=
  (u.pair v).seq (atom (by simp [arguments];exact (e x).isLt.le.trans size))

theorem sum {f : A × Fin m → ℕ} {p : Prog f} {k : ℕ}
    (size : m ≤ b) (a : m*k ≤ b) (h : ∀ i, Safe b p (x,i) ∧ f (x,i) ≤ k) :
    Safe b (Prog.sum m p) x := by
  apply Safe.cast
  apply Safe.accumulate (k:=k) size (Safe.low (Nat.zero_le b)) (by simpa using a)
  intro y i hq
  obtain ⟨u,v⟩ := h i
  have w : f (x,i)+y ≤ b := by omega
  exact ⟨(Safe.lift u).plus Safe.right w,show f (x,i)+y ≤ y+k by omega⟩

end Safe

end FastLDMI.Steps.Arithmetic
