import FastLDMI.Blocking.B13
import FastLDMI.Blocking.MarksProof

/-!
# Deterministic maximal shortest extension in a table of records

This version returns materialised masks and the actual number of
extensions. Its postcondition quantifies over all subsets of records in
the input table. No path list or reachability oracle occurs in it.
-/

namespace FastLDMI.Blocking.Root
open MM
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ} {s : Shape n}
  {w : Board K s} {g : Seed} {ε C : ℝ}

def solveMasks (g : Seed) (s : Shape n) (r : ℕ) (w : Board K s) : Result (s.Masks × ℕ) :=
  let a := solve g s r w
  let b := Marks.collect K s a.value
  let t := Marks.count s a.value
  ⟨(b.value,t.value),1+a.cost+1+b.cost+1+t.cost+2⟩

def maskTask (g : Seed) (s : Shape n) (r : ℕ) :
    Scaling.Task (Board K s) (s.Masks × ℕ) :=
  fun w z t => solveMasks g s r w = ⟨z,t⟩

theorem mask_deterministic (g : Seed) (s : Shape n) (r : ℕ) :
    Scaling.Task.Deterministic (maskTask (K := K) g s r) :=
  fun h k => Result.mk.inj (h.symm.trans k)

structure AnswerOK (K : Type) [Field K] (s : Shape n) (w : Board K s) (r : ℕ)
    (z : s.Masks × ℕ) : Prop where
  regular : s.Feasible K w (s.marked z.1)
  count : s.terminals (s.marked z.1) = 2*z.2
  limit : z.2 ≤ r
  maximal : z.2 < r → Blocked K s w (s.marked z.1)
  height : z.2 * s.height ≤ s.size
  gains : 0 < r → ¬ s.Finished K w → 0 < z.2

private theorem decode_le (L : List (Move s)) (len : L.length ≤ s.size) :
    (Marks.collect K s L).cost + 3*L.length + 7 ≤ 120*s.size^2 := by
  have h := Marks.collect_le K s L
  have := s.positive
  nlinarith

theorem square_le_scale (s : Shape n) (r : ℕ) (he : 0 < ε) :
    (s.size:ℝ)^2 ≤ scale s.size r ε := by
  have a : 1 ≤ (s.size:ℝ) := by exact_mod_cast s.positive
  have b : 1 ≤ Real.sqrt (1+(r:ℝ)) := Real.le_sqrt_of_sq_le (by simp)
  exact (show (s.size:ℝ)^2 ≤ (s.size:ℝ)^(2+ε) by
    simpa using Real.rpow_le_rpow_of_exponent_le a (show (2:ℝ) ≤ 2+ε by linarith)).trans
      (le_mul_of_one_le_right (by positivity) b)

theorem solveMasks_rate (h : Rate g ε C) (he : 0 < ε) (a : Skew w.2) (r : ℕ) :
    AnswerOK K s w r (solveMasks g s r w).value ∧
    ((solveMasks g s r w).cost:ℝ) ≤
      (overhead C ε + 120) * scale s.size (solveMasks g s r w).value.2 ε := by
  obtain ⟨v,cost⟩ := solve_rate h he a r
  have hv := v
  obtain ⟨u,hist,_,_⟩ := hv
  have bulk := v.bulk a
  have high := hist.consume.trans (Shape.mass_le _)
  constructor
  · simp only [solveMasks,Marks.count_eq]
    constructor
    · rw [Marks.collect_eq]; exact bulk.feasible
    · rw [Marks.collect_eq]; exact bulk.count
    · exact bulk.limit
    · rw [Marks.collect_eq]; exact bulk.maximal
    · exact Nat.le_trans (Nat.le_add_left _ _) high
    · exact v.progress
  · have dec := decode_le (K := K) _ hist.length_le
    have sum : (solveMasks g s r w).cost ≤ (solve g s r w).cost + 120*s.size^2 := by
      simp only [solveMasks,Marks.count_eq]
      omega
    apply (Nat.cast_le.mpr sum).trans
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,add_mul]
    simp only [solveMasks,Marks.count_eq]
    exact add_le_add cost (mul_le_mul_of_nonneg_left (square_le_scale _ _ he) (by norm_num))

theorem root_extensions (he : 0 < ε) :
    ∃ (g : Seed) (D : ℝ), 0 < D ∧ ∀ (K : Type) [Field K] [DecidableEq K]
      (n : ℕ) (s : Shape n) (r : ℕ),
      Scaling.Task.Deterministic (maskTask (K := K) g s r) ∧
      ∀ w : Board K s, Skew w.2 →
        ∃ z t, maskTask g s r w z t ∧ AnswerOK K s w r z ∧
          (t:ℝ) ≤ D * scale s.size z.2 ε := by
  obtain ⟨g,C,h⟩ := narrow he
  have hc := h.pos
  refine ⟨g,overhead C ε+120,by unfold overhead groupRate; positivity,?_⟩
  intro K inst dec n s r
  refine ⟨mask_deterministic _ _ _,?_⟩
  intro w a
  exact ⟨(solveMasks g s r w).value,(solveMasks g s r w).cost,rfl,solveMasks_rate h he a r⟩

end FastLDMI.Blocking.Root
