import NR53.DelayWire
import NR53.Amortized

/-! State-dependent iteration in the presence of installed readers. One cumulative reserve bounds every execution prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

open Finset
namespace Paced

theorem iteration (body : ℕ → (X × ℕ) × S → Episode S) (x : X)
    (s : ℕ → S) (C : ℕ) (u : ℕ → ℝ) (n : ℕ) {q K : ℕ} (l : q ≤ K)
    (step : ∀ i < n, ∀ r ≤ K, MeteredAt (body r ((x,i),s i)) (s (i+1)) (C*u i) K ∧ 1 ≤ u i) :
    MeteredAt (Flow.steps body q x (s 0) n) (s n)
      (1+(C+2:ℝ) * ∑ i ∈ range n, u i) K := by
  induction n with
  | zero =>
    simp only [MeteredAt,Flow.steps,sum_range_zero,mul_zero,add_zero,one_mul]
    exact ⟨trivial,trivial,l,by simp⟩
  | succ n ih =>
    obtain ⟨hx,hv,hr,hb⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨⟨he,hs,ht,hs₁⟩,hu⟩ := step n (by omega) _ hr
    simp only [MeteredAt,Flow.steps,hx,sum_range_succ]
    refine ⟨he,⟨hv,hs⟩,ht,?_⟩
    have t : 1 ≤ u n * (1+(K:ℝ)) := one_le_mul_of_one_le_of_one_le hu (by simp)
    push_cast
    linarith

variable {a : I → X} {n : I → ℕ} {s : I → ℕ → S} {T : I → ℝ}
  {U : I → ℕ → ℝ} {Q : I → ℕ}

theorem amortized (ht : Budget T) (hu : ∀ i j, j < n i → 1 ≤ U i j) (k : ℕ)
    (bound : ∀ i, ∑ j ∈ range (n i), U i j ≤ k*T i)
    (count : Paced F a n T Q) (init : Paced F a (fun i => s i 0) T Q)
    (step : Paced F (fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val))
      (fun j => s j.1 (j.2.val+1)) (fun j => U j.1 j.2.val) (fun j => Q j.1)) :
    Paced F a (fun i => s i (n i)) T Q := by
  obtain ⟨p,C,D,hp⟩ := step
  apply (Paced.input.pair count |>.pair init).seq
  refine ⟨.loop p,1+(C+2)*k,D,fun i q K e r => ?_⟩
  have h := iteration p.run (a i) (s i) C (U i) (n i) e
    (fun j hj u v => ⟨hp ⟨i,⟨j,hj⟩⟩ u K v r,hu i j hj⟩)
  rw [Flow.run]
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  rw [add_mul 1,one_mul,mul_assoc]
  exact add_le_add (ht i) (mul_le_mul_of_nonneg_left (bound i) (by positivity))

theorem split {b : I → Y} {t : I → Bool} (ht : Budget T)
    (test : Paced F a t T Q)
    (yes : Paced F (fun i : {i // t i = true} => a i) (fun i => b i) (fun i => T i) (fun i => Q i))
    (no : Paced F (fun i : {i // t i ≠ true} => a i) (fun i => b i) (fun i => T i) (fun i => Q i)) :
    Paced F a b T Q := by
  have h := choose (b:=b) (d:=b) ht test yes
    (no.pull (fun i : {i // t i = false} => ⟨i.val,Bool.eq_false_iff.mp i.property⟩))
  exact h.congr (by intro i;split <;> rfl)

end Paced

end NR53
