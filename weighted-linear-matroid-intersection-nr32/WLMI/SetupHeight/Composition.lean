import WLMI.SetupHeight.Branches
import WLMI.SetupHeight.TallTrace
import WLMI.SetupHeight.TallSource

/-!
# Passing an operand bound through all dimension cases of the generator

The only programs appearing in the hypotheses are a single ordinary
attempt, a single very wide attempt and the row-reduction preprocessor.
In particular, they do not include the retries, the final solver, or
the application of a square solver to the result of row reduction.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.Setup
open Twin History WeightBits LV WLMI.Uniform Epilogue
variable {r n M e D : ℕ} {s : Shape} {R : Resources} {p : Compiler}

def TallBound (R : Resources) (M e : ℕ) : Prop :=
  ∀ {r n} (hn : 0 < n), n < r → ∀ (A B : Tab ℚ r n) (w : Fin n → ℚ),
    TallBits.charged (M * inputBits A B w ^ e) (TallBits.reduction R.q hn r)
      (inputValue (input A B w))

structure ComponentBounds (R : Resources) (M e : ℕ) : Prop where
  attempt : TrialBound R M e
  wide : WideBound R M e
  tall : TallBound R M e

theorem Route.complete (hs : Route R r n s) (h : ComponentBounds R M e)
    (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    SafeShape ((M+(M+1)*24^(e+2))*inputBits A B w^(e+3*(e+2))) s
      (inputValue (input A B w)) := by
  by_cases hr : r ≤ n
  · have hM : M+1 ≤ M+(M+1)*24^(e+2) := by
      have hp : 0 < (M+1)*24^(e+2) := Nat.mul_pos (Nat.succ_pos _) (by positivity)
      omega
    have hb : 0 < inputBits A B w := by unfold inputBits; omega
    exact (hs.notTall hr h.attempt h.wide A B w).mono
      (Nat.mul_le_mul hM (Nat.pow_le_pow_right hb (by omega)))
  cases hs with
  | empty => exact safe_empty _ r n
  | easy hd => exact (hr hd.fit).elim
  | trials hd => exact (hr hd.fit).elim
  | wide _ hf => exact (hr hf).elim
  | @tall _ _ q hn ht hi =>
    intro ξ
    exact TallBits.surround_charged R.q hn A B w ht.le q ξ
      (h.tall hn ht A B w) (m:=M+1) (e:=e+2)
      (fun U V f => hi.notTall le_rfl h.attempt h.wide U V f ξ)

theorem Routed.smallBody (hr : Routed p R) (h : ComponentBounds R M e) : SmallBody p :=
  ⟨M+(M+1)*24^(e+2),e+3*(e+2),fun r n A B w ξ => (hr.2 r n).complete h A B w ξ⟩

theorem Routed.polynomial (hr : Routed p R) (hs : SmallSetup p)
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (h : ComponentBounds R M e) : PolynomialBits p :=
  hs.with_body ht (hr.smallBody h)

end WLMI.Setup
