import WLMI.History.Binary

/-! # A dimension-independent polynomial from bounds on local charges -/
noncomputable section
namespace WLMI.History
open Setup WeightBits
variable {r n b t D M k e : ℕ} {p : Compiler}

theorem worst_le (A B : Tab ℚ r n) (w : Fin n → ℚ) (D : ℕ) :
    D * max 1 n * (max 1 r)^3 ≤ D * (inputBits A B w)^4 := by
  have hn : max 1 n ≤ inputBits A B w := by unfold inputBits; omega
  have hr : max 1 r ≤ inputBits A B w := by unfold inputBits; omega
  calc
    _ ≤ D * inputBits A B w * (inputBits A B w)^3 := by gcongr
    _ = _ := by ring

theorem bound_power (hb : 1 ≤ b) (ht : t ≤ D*b^4) (hk : k ≤ M*b^e) :
    bound b t k ≤ ((D+2)^2*(M+3))*b^(e+9) := by
  have h1 : 1 ≤ b^4 := Nat.one_le_pow _ _ hb
  have h2 : 1 ≤ b^(e+1) := Nat.one_le_pow _ _ hb
  have h3 : b ≤ b^(e+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have h4 : M*b^e ≤ M*b^(e+1) := by gcongr; omega
  have ht' : t+2 ≤ (D+2)*b^4 := by rw [Nat.add_mul]; omega
  have hk' : k+b+2 ≤ (M+3)*b^(e+1) := by rw [Nat.add_mul]; omega
  calc
    _ ≤ (t+2)^2*(k+b+2) := by
      unfold bound setupBound
      exact (Nat.le_add_right _ (b*t^2+3*b*t+2*b+2*k*t+3*k+4*t+8)).trans_eq (by ring)
    _ ≤ ((D+2)*b^4)^2*((M+3)*b^(e+1)) := by gcongr
    _ = _ := by ring

theorem Fits.mono {x : V} (h : Fits b x) (hk : b ≤ k) : Fits k x where
  scalar hi := (h.scalar hi).mono hk
  natural hi := (h.natural hi).trans (Nat.pow_le_pow_right (by decide) hk)
  integer hi := (h.integer hi).trans (Nat.pow_le_pow_right (by decide) hk)
  weight hi := by
    obtain ⟨q,hq,ha⟩ := h.weight hi
    exact ⟨q,hq,ha.mono hk⟩

theorem Short.mono {x : Input ℚ r n} {ξ : Tape p r n}
    (h : Short p x ξ b) (hk : b ≤ k) : Short p x ξ k where
  setup a ha := (h.setup a ha).trans (Nat.pow_le_pow_right (by decide) hk)
  draw := h.draw.trans (Nat.pow_le_pow_right (by decide) hk)
  code := h.code.mono hk
  trace := ⟨fun e he =>
    ⟨(h.trace.1 e he).1.mono hk,(h.trace.1 e he).2.mono hk⟩,h.trace.2.mono hk⟩

def SmallOperands (p : Compiler) : Prop :=
  ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    Charges p (input A B w) ξ (M*(inputBits A B w)^e)

def PolynomialBits (p : Compiler) : Prop :=
  ∃ C h : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    Short p (input A B w) ξ (C*(inputBits A B w)^h)

/-- All the inputs are explicit, and no change is made to the tape or
the execution. The remaining hypothesis is local to products, inverses
and compiler literals. -/
theorem polynomial_of_charges
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hs : SmallOperands p) : PolynomialBits p := by
  obtain ⟨M,e,hs⟩ := hs
  refine ⟨(D+2)^2*(M+3),e+9,?_⟩
  intro r n A B w ξ
  have h := trace_bound p A B w ξ (hs r n A B w ξ) (ht r n A B w ξ)
  have hb : 1 ≤ inputBits A B w := by unfold inputBits; omega
  exact h.mono (bound_power hb (worst_le A B w D) le_rfl)

end WLMI.History
