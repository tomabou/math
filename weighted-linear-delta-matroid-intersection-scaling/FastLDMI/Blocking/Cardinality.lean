import FastLDMI.Blocking.PairedSolve
import FastLDMI.MM.Main

/-! Deterministic cardinality search over a fixed alternating table.
One program serves all finite axis types and all fields. Since the charge is a
field of the returned value, its bound refers to the same execution. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Paired
open LDMI Finset MM
noncomputable section

variable {U K : Type} [DecidableEq U] [Fintype U] [Field K] [DecidableEq K]
    {A : LDMI.Mat U K} {m : U → U} {term t s B : Finset U}
    {axis : Axis U} {x y : Axes U U} {i : U}



theorem levels_rate {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, 0 < n →
      ((Fixed.levels n:ℝ)+1) ≤ E * (n:ℝ)^ε := by
  have he2 : 0 < 2*ε := by positivity
  have hL : 0 < logFactor (2*ε) := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold logFactor
    positivity
  refine ⟨(logFactor (2*ε) + 1) * 3^ε, by positivity, ?_⟩
  intro n hn
  have hp : 0 < 3*n := by omega
  have hs : (1:ℝ) ≤ 3*(n:ℝ) := by exact_mod_cast hp
  have hm : 1 ≤ ((3:ℝ)*n)^ε := Real.one_le_rpow hs he.le
  have hh := log_cost he2 hp (show 3*n ≤ 3*n from le_rfl)
  rw [show 2*ε/2=ε by ring] at hh
  unfold Sparse.levels at hh
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
  unfold Fixed.levels
  push_cast at hh ⊢
  linarith

theorem standardRate_pos {g : Kernels} {ε X Y C D E : ℝ}
    (h : Realizes g ε X Y C D) (hE : 0 < E) :
    0 < standardRate Y C D E ε := by
  have := Fixed.rate_pos h
  unfold standardRate Fixed.finalRate
  positivity

structure AllCases (g : Kernels) (L ε : ℝ) : Prop where
  positive : 0 < L
  capped : ∀ {U K : Type} [DecidableEq U] [Fintype U] [Field K] [DecidableEq K]
    (axis : Axis U) (A : LDMI.Mat U K) (term : Finset U) (m : U → U) (cap : ℕ),
    Involution term m → Alt A →
      let r := FastLDMI.Blocking.Paired.capped g axis A term m cap
      Done A term m cap r.value ∧
        (r.cost:ℝ) ≤ L * ((axis.len+1:ℕ):ℝ)^((5:ℝ)/2+ε)
  full : ∀ {U K : Type} [DecidableEq U] [Fintype U] [Field K] [DecidableEq K]
    (axis : Axis U) (A : LDMI.Mat U K) (term : Finset U) (m : U → U),
    Involution term m → Alt A →
      let r := maximum g axis A term m
      Feasible A term m r.value ∧ Maximal A term m r.value.1 ∧
        (r.cost:ℝ) ≤ L * ((axis.len+1:ℕ):ℝ)^((5:ℝ)/2+ε)

/-- A single choice of matrix multiplication kernels independent of the input,
including its field and axis type. -/
theorem cardinality {ε : ℝ} (he : 0 < ε) :
    ∃ g L, AllCases g L ε := by
  have he' : 0 < ε/2 := by positivity
  obtain ⟨g, X, Y, C, D, hg⟩ := matrix_kernels he'
  obtain ⟨E, hE, h⟩ := levels_rate he'
  refine ⟨g, standardRate Y C D E (ε/2), standardRate_pos hg hE, ?_, ?_⟩
  · intro U K _ _ _ _ axis A term m cap hm hA
    obtain ⟨hy,hc⟩ := capped_spec hg axis hE h hm hA cap
    rw [show 2*(ε/2) = ε by ring] at hc
    exact ⟨hy, (Nat.cast_le.mpr (Nat.le_add_right _ 2)).trans hc⟩
  · intro U K _ _ _ _ axis A term m hm hA
    have hs := maximum_spec hg axis hE h hm hA
    rwa [show 2*(ε/2) = ε by ring] at hs

end
end FastLDMI.Blocking.Paired
