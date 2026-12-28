import Tests.RawScan
import Tests.RawUpper
import GMP.Simplified.Scalar
import GMP.Screen.Verify

/-!
# Two orders with the very same continuation

Given any reduced solver satisfying the usual reduced bound, form its
scalar simplify-first implementation p. Compare p with Screen.compile p.
This file compares the actual traces on the same graph. The extra work,
counted through the dispatch, can exceed the entire trace of p by an
arbitrarily large factor. The two runs then return identical masks.

The bounds concern scalar traces before the optional implementation
checks on guards, initialization of constants and sparse operations.
-/

namespace GMP.RawCosts

open Execution

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) (p : GraphicCode)

/-- The extra terms for the original scan use retained counts. -/
def extra : ℕ :=
  31 + 10*n + 96*m + 33*G.retained.card + 28*m*Nat.log 2 (RawUpper.limit G)

private theorem dispatch (a t : List Event) :
    (a ++ .assign :: .guard :: t).length = (a.length + 2) + t.length := by
  simp only [List.length_append,List.length_cons]
  omega

private theorem source : (Screen.front.eval (encode G)).1.1.1 = encode G := by
  obtain ⟨_,_,v,_⟩ := Screen.front_spec G
  exact congrArg (fun t => t.1.1) v

theorem increment :
    let x := encode G
    ((Screen.compile p).eval x).2.length ≤ extra G + (p.eval x).2.length := by
  have bound : (Screen.front.eval (encode G)).2.length + 2 ≤ extra G := RawUpper.bounded G
  by_cases yes : (Screen.front.eval (encode G)).1.2 = true
  · simp only [Screen.execution,yes,ite_true,List.length_append,List.length_cons,List.length_nil]
    exact bound.trans (Nat.le_add_right _ _)
  simp only [Screen.execution,ite_eq_right yes,source G,dispatch]
  exact Nat.add_le_add_right bound _

/-- On a miss the entire original trace is a suffix of the longer one. -/
theorem suffix (miss : Screen.probe (encode G) = none) :
    let x := encode G
    let z := (Screen.compile p).eval x
    let u := p.eval x
    z.1 = u.1 ∧
    z.2 = (Screen.front.eval x).2 ++ .assign :: .guard :: u.2 := by
  have no : ¬ (Screen.front.eval (encode G)).1.2 = true := by
    intro yes
    simp only [Screen.probe,Screen.observe,yes,ite_true] at miss
    contradiction
  simp only [Screen.execution,ite_eq_right no,source G,and_self]

def Comparison (p : GraphicCode) (C : ℝ) : Prop :=
  0 ≤ C ∧ Simplified.Priced p C ∧
  (∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
    let x := encode G
    let z := (Screen.compile p).eval x
    z.1.size = m ∧ G.Maximum (decode m z.1) ∧
    (z.2.length : ℝ) ≤ (Screen.factor+C) * allowance n m ∧
    z.2.length ≤ extra G + (p.eval x).2.length) ∧
  ∀ B : ℝ, 0 ≤ B → ∃ n m : ℕ, ∃ G : Instance (Fin n) (Fin m),
    let x := encode G
    let z := (Screen.compile p).eval x
    let u := p.eval x
    let d := (Screen.front.eval x).2.length + 2
    Screen.probe x = none ∧ z.1 = u.1 ∧ z.2.length = d + u.2.length ∧
    B * ((u.2.length : ℝ) + Simplified.price G) < (d : ℝ)

theorem compare {C : ℝ} (nn : 0 ≤ C) (price : Simplified.Priced p C) :
    Comparison p C := by
  refine ⟨nn,price,?_,?_⟩
  · intro n m G
    obtain ⟨size,opt,fee⟩ := price G
    have bound := fee.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) nn)
    have yes : Meets C G (Screen.run p (encode G)) := by
      simp only [Meets,Screen.run,erase]
      exact ⟨size,opt,bound⟩
    have ans := Screen.benefit G nn p yes
    simp only [Meets,Screen.run,erase] at ans
    exact ⟨ans.1,ans.2.1,ans.2.2,increment G p⟩
  intro B pos
  obtain ⟨n,m,G,_,_,miss,tall⟩ := RawScan.separation p (B*(C+1)) (by positivity)
  let x := encode G
  let u := p.eval x
  let z := (Screen.compile p).eval x
  let d := (Screen.front.eval x).2.length + 2
  obtain ⟨same,trace⟩ := suffix G p miss
  have eq : z.2.length = d + u.2.length := by
    change z.2 = (Screen.front.eval x).2 ++ .assign :: .guard :: u.2 at trace
    rw [trace,dispatch]
  have bill : (u.2.length : ℝ) ≤ C * Simplified.price G :=
    (price G).2.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) nn)
  have before : B*(C+1)*Simplified.price G + (u.2.length : ℝ) < (z.2.length : ℝ) := tall
  rw [eq,Nat.cast_add] at before
  refine ⟨n,m,G,miss,same,eq,?_⟩
  change B * ((u.2.length : ℝ) + Simplified.price G) < (d : ℝ)
  have strict := lt_of_add_lt_add_right before
  apply lt_of_le_of_lt _ strict
  rw [mul_assoc B,add_mul C 1,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add bill le_rfl) pos

/-- Apply this to the reduced solver used to construct `GMP.simplified`.
The chosen scalar continuation and its constant precede all dimensions. -/
theorem paired {q : GMP.Solver} {C : ℝ} (nn : 0 ≤ C)
    (valid : Reduction.ArrayCode.Reduced q C) :
    ∃ p : GraphicCode, ∃ D : ℝ, Comparison p D := by
  obtain ⟨p,D,pos,ok⟩ := Simplified.scalar nn valid
  exact ⟨p,D,compare p pos ok⟩

#print axioms paired

end GMP.RawCosts
