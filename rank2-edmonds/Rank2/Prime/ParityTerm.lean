import Rank2.Prime.ParityFactor
import Rank2.Prime.ParityAnswer
import Rank2.Prime.ExponentExact

/-! The recovered parity mask specifies all exponents and the numerical value
of the coefficient of the named maximum minor, with no cancellation even in
characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Pencil MvPolynomial

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}
    {y : Primal.Report n n m}

theorem active_point {a : Data n p m K} (h : base a = 0) (s : Support m)
    (f : K →+* L) :
    (atPoint a (Support.all m) (switch s)).map f = (u a).map f * active s * (v a).map f := by
  have he : scales (masked (Support.all m) (switch s : Fin m → K)) = active s := by
    simp [scales,active,masked,Support.all]
  have ht : (active s : Panel (Fin m) K).map f = active s := by
    ext i j : 1
    by_cases hi : i = j
    · subst j
      cases hj : s i.1 <;> simp [active,switch,hj]
    · simp [active,hi]
  rw [atPoint_formula,h,zero_add,he,Matrix.map_mul,Matrix.map_mul,ht]

theorem homogeneous_minor {a : Data n p m K} (h : base a = 0) (hr : 2 * count s = r)
    (I : Fin r → Fin n) (J : Fin r → Fin p) :
    minor a s I J =
      monomial (exponent s) ((atPoint a (Support.all m) (switch s)).submatrix I J).det := by
  apply IsFractionRing.injective (Pol m K) (Exponent.Fld m K)
  change Exponent.frac _ = Exponent.frac _
  rw [minor,Exponent.frac_mono,RingHom.map_det]
  change (((symbolic a s).map (algebraMap (Pol m K) (Exponent.Fld m K))).submatrix I J).det = _
  rw [symbolic_formula,h,Matrix.map_zero _ (map_zero _),zero_add,scaled_det s hr,
    (liftHom m K).map_det]
  change _ = (((atPoint a (Support.all m) (switch s)).map (liftHom m K)).submatrix I J).det * _
  rw [active_point h]

theorem effective_coefficient {a : Data n p m K} (h : base a = 0)
    (hr : 2 * count s = r) (I : Fin r → Fin n) (J : Fin r → Fin p) :
    (minor a (Support.all m) I J).coeff (exponent s) =
      ((atPoint a (Support.all m) (switch s)).submatrix I J).det := by
  have he : Allowed s (exponent s) := by
    intro i hi
    by_contra h
    exact (Finsupp.mem_support_iff.mp hi) (by simp [digits,h])
  rw [← (coeff_erase s (exponent s) (minor a (Support.all m) I J)).1 he,
    erase_minor a (Support.le_all s),homogeneous_minor h hr,
    coeff_monomial,ite_eq_left rfl]

theorem Answer.exact (h : Answer a y) (ha : Form a) : Exponent.Exact a y (digits y.2.1) := by
  obtain ⟨I,h₀,h₁,hd⟩ := h.principal
  refine ⟨?_,I,I,h₀,h₁,?_⟩
  · intro i
    cases hi : y.2.1 i <;> simp [hi,digits]
  · change (minor a (Support.all m) I I).coeff (exponent y.2.1) ≠ 0
    rwa [effective_coefficient ha.1 h.twice]

end Rank2.Parity

