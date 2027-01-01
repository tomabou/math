import WLMI.SetupHeight.Rules
import WLMI.History.Polynomial

/-!
# Separating the compiler and the interpreter

A polylogarithmic operand exponent for a dimension compiler gives an
unconditional polynomial bound on its registers once the time bound is
known. Only the charges of the *body* remain for a full execution.
-/
noncomputable section
namespace WLMI.Setup
open WeightBits
variable {p : Compiler} {r n D : ℕ}

def SmallSetup (p : Compiler) : Prop :=
  ∃ e : ℕ, ∀ r n : ℕ, SafeGen ((Nat.clog 2 (max r n) + 2)^e) p (r,n)

def SmallBody (p : Compiler) : Prop :=
  ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    ∀ a ∈ (History.body p (input A B w) ξ).events,
      History.charge a.1 a.2 ≤ 2^(M * (History.inputBits A B w)^e)

theorem SmallSetup.dimension_bound (h : SmallSetup p) :
    ∃ M e : ℕ, ∀ r n, SafeGen (M * (1+r+n)^e) p (r,n) := by
  obtain ⟨e,he⟩ := h
  refine ⟨2^e,e,fun r n => (he r n).mono ?_⟩
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have hl : Nat.clog 2 (max r n) ≤ max r n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  omega

theorem SmallSetup.explicit (h : SmallSetup p) :
    ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ),
      SafeGen (M * (History.inputBits A B w)^e) p (r,n) := by
  obtain ⟨M,e,he⟩ := h.dimension_bound
  refine ⟨M,e,fun r n A B w => (he r n).mono ?_⟩
  exact Nat.mul_le_mul_left M (Nat.pow_le_pow_left
    (show 1+r+n ≤ History.inputBits A B w by unfold History.inputBits; omega) _)

theorem SmallSetup.combine (h : SmallSetup p) (g : SmallBody p) : History.SmallOperands p := by
  obtain ⟨M,e,he⟩ := h.explicit
  obtain ⟨N,f,hf⟩ := g
  refine ⟨M+N,e+f,?_⟩
  intro r n A B w ξ
  let b := History.inputBits A B w
  have hb : 0 < b := by unfold b History.inputBits; omega
  have hm : M*b^e ≤ (M+N)*b^(e+f) :=
    Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right hb (Nat.le_add_right ..))
  have hn : N*b^f ≤ (M+N)*b^(e+f) :=
    Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right hb (Nat.le_add_left ..))
  exact ⟨(he r n A B w).mono hm,fun a ha =>
    (hf r n A B w ξ a ha).trans (Nat.pow_le_pow_right (by decide) hn)⟩

theorem SmallSetup.with_body (h : SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (g : SmallBody p) : History.PolynomialBits p :=
  History.polynomial_of_charges ht (h.combine g)

def SetupPeak (p : Compiler) (r n b : ℕ) : Prop :=
  (∀ a ∈ SetupBits.history p (r,n), a.peak ≤ 2^b) ∧
  drawPeak (p.run (r,n)).1.1 ≤ 2^b ∧ Within b (p.run (r,n)).1.2

/-- All setup registers, the generated tape and all tree parameters
have polynomial bit length. This conclusion has no hypothesis about
products or inversions in the body. -/
theorem SmallSetup.polynomial (h : SmallSetup p)
    (ht : ∀ r n, (p.run (r,n)).2 ≤ D * max 1 n * (max 1 r)^3) :
    ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M * (1+r+n)^e) := by
  obtain ⟨M,e,he⟩ := h.dimension_bound
  refine ⟨(D+2)^2*(M+3),e+9,?_⟩
  intro r n
  let b := 1+r+n
  have hr : r ≤ 2^b := (show r ≤ b by unfold b; omega).trans Nat.lt_two_pow_self.le
  have hn : n ≤ 2^b := (show n ≤ b by unfold b; omega).trans Nat.lt_two_pow_self.le
  obtain ⟨_,hg,hd,hc⟩ := SetupBits.compiler p hr hn (he r n)
  have hb : 1 ≤ b := by unfold b; omega
  have hl : D * max 1 n * (max 1 r)^3 ≤ D*b^4 := by
    have h₁ : max 1 n ≤ b := by unfold b; omega
    have h₂ : max 1 r ≤ b := by unfold b; omega
    calc
      _ ≤ D*b*b^3 := Nat.mul_le_mul (Nat.mul_le_mul_left D h₁) (Nat.pow_le_pow_left h₂ _)
      _ = _ := by ring
  have h₀ := History.bound_power hb ((ht r n).trans hl)
    (show M * b^e ≤ M * b^e from le_rfl)
  have h₁ : b + (p.run (r,n)).2*(M*b^e+2) ≤ (D+2)^2*(M+3)*b^(e+9) := by
    apply le_trans _ (History.setup_le.trans h₀)
    unfold History.setupBound
    omega
  have h₂ := Nat.pow_le_pow_right (n:=2) (by decide) h₁
  exact ⟨fun a ha => (hg a ha).trans h₂,hd.trans h₂,hc.mono h₁⟩

end WLMI.Setup
