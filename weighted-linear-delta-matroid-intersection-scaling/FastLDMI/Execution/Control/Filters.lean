import FastLDMI.Execution.Control.Count
import FastLDMI.Numeric.Code.Select

/-! Scalar filters evaluate an individual predicate for every slot, even if its input membership bit is false. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

namespace Safe
variable {x : A}

theorem read {f : A → Fin m → B} {e : A → Fin m} {p : Prog f} {q : Prog e}
    (u : Safe b p x) (v : Safe b q x) (h : m ≤ b) :
    Safe b (p.read q) x :=
  (u.pair v).seq (atom (by simp [arguments];omega))

theorem finEq {f g : A → Fin m} {p : Prog f} {q : Prog g}
    (u : Safe b p x) (v : Safe b q x) (h : m ≤ b) :
    Safe b (Prog.eq .index p q) x :=
  (u.pair v).seq (atom (by simp [arguments,equalArgs];omega))

theorem ruleEq {f g : A → Rule} {p : Prog f} {q : Prog g}
    (u : Safe b p x) (v : Safe b q x) :
    Safe b (Prog.eq .rule p q) x :=
  (u.pair v).seq (atom (by simp [arguments,equalArgs]))

theorem tag {r : Rule} : Safe b (Prog.tag r) x := atom (by simp [arguments])

theorem mask {t : A × Fin m → Prop} [DecidablePred t]
    {q : Prog (fun y => decide (t y))} (size : m ≤ b) (a : ∀ i, Safe b q (x,i)) :
    Safe b (Prog.mask m q) x := by
  apply Safe.cast
  exact within_cells size a

theorem filter {s : A → Mask m} {t : A × Fin m → Prop} [DecidablePred t]
    {p : Prog s} {q : Prog (fun y => decide (t y))}
    (u : Safe b p x) (size : m ≤ b) (a : ∀ i, Safe b q (x,i)) :
    Safe b (p.filter q) x := by
  apply Safe.cast
  apply Safe.bind u
  apply Safe.mask size
  intro i
  exact (Safe.left.snd.member Safe.right size).both
    ((Safe.left.fst.pair Safe.right).seq (a i))

end Safe

end FastLDMI.Steps.Arithmetic
