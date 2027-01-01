import WLMI.SetupHeight.Retry
import WLMI.SetupHeight.Prepared

/-!
# The generated solver on empty inputs and the direct deterministic branch

A deterministic solver is also called after an arbitrary number of
failed attempts. Its nonlinear operands satisfy the same quadratic
bound independently of what preceded it.
-/
noncomputable section
namespace WLMI.Setup
open Twin History WeightBits BodyHeight LV WLMI.Uniform Epilogue PivotBits.TraceCheck

variable {k m n r D : ℕ} {R : Resources} {s : Shape} {p : Compiler} {Ω : Type}

def Simple (R : Resources) (r n : ℕ) : Prop :=
  r = 0 ∨ n = 0 ∨ (Domain r n ∧ n*r^3 ≤ R.threshold r n)

theorem safe_empty (x : V) (r n : ℕ) :
    SafeShape k (Twin.code (Tall.emptyRun ℚ r n)) x := by
  intro
  exact free rfl

theorem safe_default (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    OK ((inputBits A B w)^2) (tree (deterministic ℚ r n)) (inputValue (input A B w)) := by
  have h : OK (r*(matrixBits A B+r)) _ _ := deterministic_trace (input A B w)
  apply h.mono
  unfold inputBits
  rw [sq]
  apply Nat.mul_le_mul <;> omega

theorem safe_cutoff {a : Instance ℚ r n Ω} (A B : Tab ℚ r n) (w : Fin n → ℚ)
    (h : SafeShape k (Twin.code a) (inputValue (input A B w))) (m : ℕ) :
    SafeShape (max k ((inputBits A B w)^2)) (Twin.code (cutoff a m))
      (inputValue (input A B w)) :=
  safe_retry (h.mono (le_max_left ..)) ((safe_default A B w).mono (le_max_right ..)) _

theorem Route.simple (hs : Route R r n s) (h : Simple R r n)
    (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    SafeShape ((inputBits A B w)^2) s (inputValue (input A B w)) := by
  cases hs with
  | empty => exact safe_empty _ r n
  | easy => exact fun _ => certain_size A B w _
  | trials hd ht =>
    have := hd.pos
    have := hd.len
    rcases h with h|h|h
    · omega
    · omega
    · exact (ht h.2).elim
  | wide hr hn hw =>
    rcases h with h|h|h
    · omega
    · omega
    · exact (not_le_of_gt hw h.1.high).elim
  | tall hn hr =>
    rcases h with h|h|h
    · omega
    · omega
    · exact (not_le_of_gt hr h.1.fit).elim

def PolynomialOn (p : Compiler) (P : ℕ → ℕ → Prop) :=
  ∃ M e : ℕ, ∀ r n, P r n → ∀ (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    History.Short p (input A B w) ξ (M * inputBits A B w ^ e)

theorem simple_polynomial (hr : Routed p R) (hs : SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3) :
    PolynomialOn p (Simple R) := by
  obtain ⟨M,e,hM⟩ := hs.explicit
  refine ⟨(D+2)^2*(M+1+3),e+2+9,?_⟩
  intro r n h A B w ξ
  let b := inputBits A B w
  have hb : 1 ≤ b := by unfold b inputBits; omega
  have g : M*b^e ≤ (M+1)*b^(e+2) :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hb (Nat.le_add_right ..))
  have f : b^2 ≤ (M+1)*b^(e+2) :=
    (Nat.pow_le_pow_right hb (Nat.le_add_left ..)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hc : Charges p (input A B w) ξ ((M+1)*b^(e+2)) :=
    ⟨(hM _ _ A B w).mono g,(((hr.2 r n).simple h A B w).mono f) ξ⟩
  exact (trace_bound p A B w ξ hc (ht r n A B w ξ)).mono
    (bound_power hb (worst_le A B w D) le_rfl)

end WLMI.Setup
