import WLMI.SetupHeight.CheckedTrial

/-! # Combining the bounds for independent parts of the compiler -/
noncomputable section
namespace WLMI.Setup
open Twin History WeightBits LV WLMI.Uniform Epilogue
variable {r n k M e j f D : ℕ} {R : Resources} {p : Compiler}

theorem lift_size (hm : M ≤ j) (he : e ≤ f)
    (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    M * inputBits A B w ^ e ≤ j * inputBits A B w ^ f :=
  Nat.mul_le_mul hm (Nat.pow_le_pow_right (by unfold inputBits; omega) he)

theorem combine (hc : CandidateBound R M e) (hw : WideBound R j f) :
    ComponentBounds R (M + TallBits.overhead R.q + j) (e + 4 + f) := by
  constructor
  · intro r n h hs A B w
    exact (hc.trials h hs A B w).mono (lift_size (by omega) (by omega) A B w)
  · intro r n hr hn h A B w
    exact (hw hr hn h A B w).mono (lift_size (by omega) (by omega) A B w)
  · intro r n hn h A B w
    exact (tall_bound R hn h A B w).mono (lift_size (by omega) (by omega) A B w)

theorem Routed.polynomialOn {P : ℕ → ℕ → Prop} (hr : Routed p R) (hs : SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hb : ∀ {r n s}, Route R r n s → P r n → ∀ (A B : Tab ℚ r n) (w : Fin n → ℚ),
      SafeShape (M * inputBits A B w ^ e) s (inputValue (input A B w))) :
    PolynomialOn p P := by
  obtain ⟨J,a,hJ⟩ := hs.explicit
  refine ⟨(D+2)^2*(J+M+3),a+e+9,?_⟩
  intro r n h A B w ξ
  have hk : 1 ≤ inputBits A B w := by unfold inputBits; omega
  have hc : Charges p (input A B w) ξ ((J+M)*inputBits A B w^(a+e)) :=
    ⟨(hJ _ _ A B w).mono (lift_size (by omega) (by omega) A B w),
      ((hb (hr.2 r n) h A B w).mono (lift_size (by omega) (by omega) A B w)) ξ⟩
  exact (trace_bound p A B w ξ hc (ht r n A B w ξ)).mono
    (bound_power hk (worst_le A B w D) le_rfl)

end WLMI.Setup
