import FastLDMI.Window.Lead

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {I J V K : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] [Field K]
  {r : I → ℕ} {q : J → ℕ} {a : I} {b : J} {n m : ℕ} {x : V → I → K} {y : V → J → K}
  {p : I → J} {C : J → I → K} {d : V → ℕ} {P H : Finset V}
  {u : Option (V × I)} {v : Option (V × J)} {h : V} {f : V → K}

/-! # Maximum detected coordinate and its first nonzero position -/

inductive Gold (r : I → ℕ) (n : ℕ) (x : V → I → K) (P : Finset V)
    (d : V → ℕ) : Option (V × I) → Prop
  | miss (absent : ∀ i ∈ P, ∀ a, ¬ Touch r n (x i) a) : Gold r n x P d none
  | hit {i a} (good : i ∈ P) (first : Lead r n (x i) a)
      (dominates : ∀ j ∈ P, ∀ b, Touch r n (x j) b → d j ≤ d i) :
      Gold r n x P d (some (i,a))

def suffix (d : V → ℕ) (P H : Finset V) :=
  H ⊆ P ∧ ∀ i ∈ H, ∀ j ∈ P, d i ≤ d j → j ∈ H

def select (H : Finset V) (u : Option (V × I)) := u.filter fun t => decide (t.1 ∈ H)

def carry (p : I → J) (u : Option (V × I)) := u.map fun t => (t.1,p t.2)

namespace Gold
variable (a₀ : Gold r n x P d u)
include a₀

omit [Fintype I] [Fintype V] in
theorem select_ok (z : suffix d P H) : Gold r n x H d (select H u) := by
  cases a₀ with
  | miss k => exact .miss fun i t => k _ (z.1 t)
  | @hit i a g e j =>
    by_cases t : i ∈ H
    · simpa [select,Option.filter,t] using
        (Gold.hit t e (fun v h => j v (z.1 h)) : Gold r n x H d (some (i,a)))
    show Gold r n x H d _
    rw [show select H (some (i,a)) = none by simp [select,Option.filter,t]]
    exact .miss fun v h b q => t (z.2 v h i g (j v (z.1 h) b q))

omit [Fintype J] [Fintype V] [DecidableEq V] in
theorem carry_ok (z : Rise r q n m p C) (e : ∀ i ∈ P, Transport q m C (x i) (y i)) :
    Gold q m y P d (carry p u) := by
  cases a₀ with
  | miss k =>
    refine .miss fun i t b w => ?_
    obtain ⟨j,v,_⟩ := z.recall (e i t) w
    exact k i t j v
  | hit g k j =>
    refine .hit g (z.lead (e _ g) k) fun i t b w => ?_
    obtain ⟨v,r,_⟩ := z.recall (e i t) w
    exact j i t v r

end Gold

end
end FastLDMI.Gliding
