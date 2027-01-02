import NR15

/-! Express the theorem using natural logarithms of n+r and 2+W.
The change in the constant is independent of the entire input. -/
set_option autoImplicit false
noncomputable section
namespace NR15
open NR53 NR53.Paired NR53.Phase Finset Matrix

namespace LogCost

theorem shifted (x : ℕ) :
    (logFactor x:ℝ) ≤ (Real.log 2)⁻¹ * Real.log (2 + (x:ℝ)) := by
  have h : (2:ℝ)^logFactor x ≤ (x:ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (show x + 2 ≠ 0 by omega)
  rw [← div_eq_inv_mul,le_div_iff₀ (Real.log_pos (by norm_num)),← Real.log_pow,add_comm (2:ℝ)]
  exact Real.log_le_log (by positivity) h

theorem dimension {n r : ℕ} (s : 2 ≤ n+r) :
    (logFactor (n+r):ℝ) ≤ (2/Real.log 2)*Real.log ((n:ℝ)+r) := by
  have h : (2:ℝ) ≤ n+(r:ℝ) := by exact_mod_cast s
  have v : (2:ℝ) + (n+(r:ℝ)) ≤ (n+(r:ℝ))^2 := by
    nlinarith [sq_nonneg ((n+(r:ℝ))-2)]
  refine (shifted _).trans ?_
  rw [Nat.cast_add]
  have t := Real.log_le_log (by positivity) v
  rw [Real.log_pow] at t
  refine (mul_le_mul_of_nonneg_left t (inv_nonneg.mpr
    (Real.log_nonneg (by norm_num)))).trans_eq ?_
  push_cast
  ring

def constant (C d : ℕ) : ℝ :=
  C + (C:ℝ) * (2 / Real.log 2)^d * (Real.log 2)⁻¹

theorem grows (C d : ℕ) : (C:ℝ) ≤ constant C d := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold constant
  exact le_add_of_nonneg_right (by positivity)

theorem cost {n r W C d : ℕ} (s : 2 ≤ n+r) (e : ℝ) :
    (C:ℝ) * n * (r:ℝ)^e * (logFactor (n+r):ℝ)^d * logFactor W ≤
      constant C d * n * (r:ℝ)^e * Real.log ((n:ℝ)+r)^d * Real.log (2 + (W:ℝ)) := by
  have a : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have b : 0 ≤ Real.log ((n:ℝ)+r) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n+r by omega))
  have c : 0 ≤ Real.log (2+(W:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) W])
  calc
    _ ≤ (C:ℝ)*n*(r:ℝ)^e * ((2/Real.log 2)*Real.log ((n:ℝ)+r))^d *
        ((Real.log 2)⁻¹ * Real.log (2+(W:ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (dimension s) d) (by positivity)) (shifted W) (by positivity) (by positivity)
    _ = ((C:ℝ)*(2/Real.log 2)^d*(Real.log 2)⁻¹)*n*(r:ℝ)^e *
        Real.log ((n:ℝ)+r)^d * Real.log (2+(W:ℝ)) := by rw [mul_pow];ring
    _ ≤ _ := by
      unfold constant
      gcongr
      exact le_add_of_nonneg_left (by positivity)

end LogCost

/-- The natural-logarithm version of the external specification. -/
theorem weighted_linear_matroid_parity_log (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (pos : 0 < ε) :
  ∃ (program : Flow F (Data F) (Mem Bool)) (C : ℝ) (d : ℕ), 0 < C ∧
    ∀ (r p n : ℕ) (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ)
      (π : Fin p × Bool ≃ Fin n) (W : ℕ), (∀ i, (w i).natAbs ≤ W) →
    ∃! result : Mem Bool × ℕ,
      program.Returns (data A w π) result.1 result.2 ∧
      program.Audited 0 (data A w π) ∧
      let J := univ.filter (fun i : Fin p => result.1 i.val)
      let columns (K : Finset (Fin p)) :=
        A.submatrix id (fun j : ↥K × Bool => π (j.1.val, j.2))
      (columns J).rank = 2 * J.card ∧
      (∀ K : Finset (Fin p), (columns K).rank = 2 * K.card →
        ∑ i ∈ K, w i ≤ ∑ i ∈ J, w i) ∧
      (∀ i : ℕ, p ≤ i → result.1 i = false) ∧
      if r = 0 ∨ n = 0 then
        (result.2:ℝ) ≤ C ∧ J = ∅ ∧ result.1 = (fun _ => false)
      else
        (result.2 : ℝ) ≤ C * (n : ℝ) * (r : ℝ) ^ ((3 : ℝ)/2 + ε) *
          Real.log ((n:ℝ) + r)^d * Real.log (2 + (W:ℝ)) := by
  obtain ⟨f,C,d,hC,h⟩ := weighted_linear_matroid_parity F ε pos
  refine ⟨f,LogCost.constant C d,d,lt_of_lt_of_le
    (show (0:ℝ) < C by exact_mod_cast hC) (LogCost.grows _ _),?_⟩
  intro r p n A w π W abs
  obtain ⟨y,⟨run,audit,rank,best,mask,bill⟩,_⟩ := h r p n A w π W abs
  refine ⟨y,⟨run,audit,rank,best,mask,?_⟩,
    fun _ v => Prod.ext (Flow.unique v.1 run).1 (Flow.unique v.1 run).2⟩
  by_cases z : r = 0 ∨ n = 0
  · rw [ite_eq_left z] at bill ⊢
    exact ⟨(Nat.cast_le.mpr bill.1).trans (LogCost.grows _ _),bill.2⟩
  rw [ite_eq_right z] at bill ⊢
  exact bill.trans (LogCost.cost (by omega) _)

end NR15

#print axioms NR15.weighted_linear_matroid_parity_log

