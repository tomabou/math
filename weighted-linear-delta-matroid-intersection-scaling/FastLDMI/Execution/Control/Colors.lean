import FastLDMI.Execution.Control.Rules

/-! The color totals and every intermediate partial sum are bounded by the product of the vertex capacity and the scalar score limit. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}
namespace Safe
variable {F : A → HeapTree t m} {U : A → Mask t} {V : A → Fin m}
  {p : Prog F} {q : Prog U} {w : Prog V} {x : A}

variable {P : A → Mask m} {W : A × Fin m → ℕ} {j : Prog P} {e : Prog W} {k : ℕ}

theorem sideScore (u : Safe b p x) (a : Safe b j x) (s : m ≤ b) (h : m*k ≤ b)
    (d : ∀ i, Safe b e (x,i) ∧ W (x,i) ≤ k) (c : Bool) :
    Safe b (p.sideScore j e c) x := by
  apply Safe.bind (a.filter s (fun _ => ((Safe.lift u.shade).read Safe.right s).boolEq Safe.flag))
  apply Safe.sumOn Safe.right s h
  exact fun i => ⟨(Safe.left.fst.pair Safe.right).seq (d i).1,(d i).2⟩

theorem side_le (z : HeapTree t m) (l : Mask m) (f : Fin m → ℕ) (d : ∀ i, f i ≤ k)
    (c : Bool) : z.sideScore l f c ≤ m*k := by
  let y := l.filter (fun i => z.shade i = c)
  refine (Finset.sum_le_card_nsmul y f k (fun i _ => d i)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right k (count_le y)

theorem choose (u : Safe b p x) (a : Safe b j x) (s : m ≤ b) (h : m*k ≤ b)
    (d : ∀ i, Safe b e (x,i) ∧ W (x,i) ≤ k) : Safe b (p.choose j e) x := by
  have bound (c : Bool) := (side_le (F x) (P x) (fun i => W (x,i)) (fun i => (d i).2) c).trans h
  apply Safe.bind ((u.sideScore a s h d false).le (u.sideScore a s h d true)
    (bound false) (bound true))
  apply (Safe.lift a).filter s
  exact fun _ => ((Safe.lift (Safe.lift u.shade)).read Safe.right s).boolEq Safe.left.snd

end Safe
end FastLDMI.Steps.Arithmetic
