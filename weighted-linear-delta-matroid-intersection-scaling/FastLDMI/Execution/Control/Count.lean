import FastLDMI.Execution.Control.Backwards
import FastLDMI.Numeric.Code.Motion

/-! Each live count is a descending sum of at most one per candidate. The membership test is an indexed bit read at the current key. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

namespace Safe
variable {x : A}

theorem sumOn {s : A → Mask m} {f : A × Fin m → ℕ} {q : Prog s} {p : Prog f}
    {k : ℕ} (u : Safe b q x) (size : m ≤ b) (a : m*k ≤ b)
    (h : ∀ i, Safe b p (x,i) ∧ f (x,i) ≤ k) :
    Safe b (q.sumOn p) x := by
  apply Safe.cast
  apply Safe.sum size a
  intro i
  obtain ⟨v,w⟩ := h i
  refine ⟨Safe.branch ((Safe.lift u).member Safe.right size) (fun _ => v)
    (fun _ => Safe.low (Nat.zero_le _)),?_⟩
  split
  · exact w
  · exact Nat.zero_le _

theorem pop (h : m ≤ b) (a : 0 < b) {s : Mask m} : Safe b (Prog.pop m) s := by
  apply Safe.cast
  exact Safe.copy.sumOn (k:=1) h (by simpa using h) (fun _ => ⟨Safe.low a,le_rfl⟩)

theorem card {s : A → Mask m} {p : Prog s} (u : Safe b p x) (h : m ≤ b) (a : 0 < b) :
    Safe b p.card x := u.seq (pop h a)

end Safe

theorem count_safe (p : 0 < n) (a : t ≤ n) (s : Mask t) : Safe n (Prog.count t) s :=
  Safe.copy.card a p

end FastLDMI.Steps.Arithmetic
