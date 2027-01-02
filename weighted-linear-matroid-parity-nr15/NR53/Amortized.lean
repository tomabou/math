import NR53.Budget

/-! Uniform variable-cost loops. Credit is a proof quantity, not a
component of the executable state. Every guard and every visit, including
visits after an early exit in a bounded loop, must be covered. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {I : Type*} {X S Y F : Type} [Field F] [DecidableEq F]
variable {a : I → X} {n : I → ℕ} {s : I → ℕ → S} {T : I → ℝ}
  {U : I → ℕ → ℝ}

theorem iterations_charge (body : (X × ℕ) × S → S × ℕ) (x : X)
    (state : ℕ → S) (C : ℕ) (u : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, (body ((x,i),state i)).1 = state (i+1) ∧
      ((body ((x,i),state i)).2 : ℝ) ≤ C*u i ∧ 1 ≤ u i) :
    (iterations body x (state 0) n).1 = state n ∧
    ((iterations body x (state 0) n).2 : ℝ) ≤ 1 + (C+2:ℝ) * ∑ i ∈ range n, u i := by
  induction n with
  | zero => simp [iterations]
  | succ n ih =>
    obtain ⟨hx,hb⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨he,ht,hu⟩ := step n (by omega)
    simp only [iterations,hx,sum_range_succ]
    refine ⟨he,?_⟩
    push_cast
    linarith

theorem Paid.amortized (ht : Budget T) (hu : ∀ i j, j < n i → 1 ≤ U i j) (k : ℕ)
    (bound : ∀ i, (∑ j ∈ range (n i), U i j) ≤ k*T i)
    (count : Paid F a n T) (init : Paid F a (fun i => s i 0) T)
    (step : Paid F (fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val))
      (fun j => s j.1 (j.2.val+1)) (fun j => U j.1 j.2.val)) :
    Paid F a (fun i => s i (n i)) T := by
  obtain ⟨p,C,hp⟩ := step
  apply (Paid.input.pair count |>.pair init).seq
  refine ⟨.loop p,1+(C+2)*k,fun i => ?_⟩
  have h := iterations_charge p.run (a i) (s i) C (U i) (n i)
    (fun j hj => ⟨(hp ⟨i,⟨j,hj⟩⟩).1,(hp ⟨i,⟨j,hj⟩⟩).2,hu i j hj⟩)
  refine ⟨h.1,h.2.trans ?_⟩
  push_cast
  rw [add_mul 1,one_mul,mul_assoc]
  exact add_le_add (ht i) (mul_le_mul_of_nonneg_left (bound i) (by positivity))

theorem Paid.credit (ht : Budget T) (hu : ∀ i j, j < n i → 1 ≤ U i j)
    (credit : I → ℕ → ℝ) (k : ℕ) (start : ∀ i, credit i 0 ≤ k*T i)
    (finish : ∀ i, 0 ≤ credit i (n i))
    (spend : ∀ i j, j < n i → U i j + credit i (j+1) ≤ credit i j)
    (count : Paid F a n T) (init : Paid F a (fun i => s i 0) T)
    (step : Paid F (fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val))
      (fun j => s j.1 (j.2.val+1)) (fun j => U j.1 j.2.val)) :
    Paid F a (fun i => s i (n i)) T := by
  apply Paid.amortized ht hu k _ count init step
  intro i
  calc
    _ ≤ ∑ j ∈ range (n i), (credit i j - credit i (j+1)) :=
      sum_le_sum (fun j hj => le_sub_iff_add_le.mpr (spend i j (mem_range.mp hj)))
    _ = credit i 0 - credit i (n i) := sum_range_sub' _ _
    _ ≤ _ := (sub_le_self _ (finish i)).trans (start i)

end NR53
