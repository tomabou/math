import WLMI.History.Polynomial

/-! # One exponent for peak sizes and charged scalar encodings -/
noncomputable section
namespace WLMI.History
open Setup WeightBits
variable {D : ℕ} {p : Compiler}

/-- Include every intermediate scalar under shared handles in the maximum,
and one scalar per record (or the setup peak) in the sum. -/
def PolynomialTotal (p : Compiler) : Prop :=
  ∃ C h : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    let x := input A B w
    let m := C*(inputBits A B w)^h
    Short p x ξ m ∧ ∀ f, Selects (body p x ξ).events f → summed p x ξ f ≤ m

theorem PolynomialBits.total
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hs : PolynomialBits p) : PolynomialTotal p := by
  obtain ⟨C,h,hs⟩ := hs
  refine ⟨C + D*(2*C+3),h+4,?_⟩
  intro r n A B w ξ
  let b := inputBits A B w
  have hb : 1 ≤ b := by unfold b inputBits; omega
  have hp := Nat.one_le_pow h b hb
  have hu := hs r n A B w ξ
  constructor
  · exact hu.mono (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_right hb (Nat.le_add_right h 4)))
  intro f hf
  apply (hu.total hf).trans
  have h1 : 2*(C*b^h)+3 ≤ (2*C+3)*b^h := by
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have h2 := (ht r n A B w ξ).trans (worst_le A B w D)
  calc
    _ ≤ D*b^4*((2*C+3)*b^h) := Nat.mul_le_mul h2 h1
    _ = D*(2*C+3)*b^(h+4) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)

end WLMI.History
