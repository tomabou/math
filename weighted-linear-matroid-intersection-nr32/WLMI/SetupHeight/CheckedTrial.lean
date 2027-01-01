import WLMI.SetupHeight.ReviewBound
import WLMI.SetupHeight.Methods

/-!
# Only the three candidate computations enter the remaining ordinary-trial hypothesis

Inputs to these computations are the actual two padded objectives of one
attempt. The random mask, auxiliary coins and private tapes are unrestricted.
The charge condition stops exactly at the candidate's own timeout.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace WLMI.Setup
open Twin History WeightBits LV WLMI.Uniform Epilogue
variable {r n k j M e D l b t d : ℕ} {R : Resources} {p : Compiler}

theorem Limited.mono {X Y : Type} {f : Jet ℚ X Y} {z : V} (h : Limited k t f z)
    (hk : k ≤ j) : Limited j t f z := SafeShape.mono h hk

theorem Methods.mono {F : Book r (Dummy.size r n) l b t} {Q : MM.Square}
    {hd : d.Prime} {z : Border.Full ℚ r n} (h : Methods k F Q hd z)
    (hk : k ≤ j) : Methods j F Q hd z :=
  ⟨fun a => (h.radix a).mono hk,fun a => (h.mix a).mono hk,fun a => (h.roll a).mono hk⟩

def CandidateBound (R : Resources) (M e : ℕ) : Prop :=
  ∀ {r n} (h : Domain r n) (hs : ¬ n*r^3 ≤ R.threshold r n)
    (A B : Tab ℚ r n) (w : Fin n → ℚ) (x : Dummy.Points r) (i : Bool),
    Methods (M * inputBits A B w ^ e) (book R h (R.enough h hs)) R.q
      (prime_degree (Epilogue.width R.N n)).1 (FieldHeight.prepared A B w x i)

theorem CandidateBound.trials (hc : CandidateBound R M e) :
    TrialBound R (M + TallBits.overhead R.q) (e + 4) := by
  intro r n h hs A B w
  let s := inputBits A B w
  let k := (M+TallBits.overhead R.q)*s^(e+4)
  have hr := h.pos
  have hsr : r ≤ s := by unfold s inputBits; omega
  have hb : matrixBits A B ≤ s := by unfold s inputBits; omega
  have hp : 0 < s := by omega
  have hv : TallBits.overhead R.q * s^4 ≤ k :=
    Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right hp (by omega))
  have hm : M * inputBits A B w^e ≤ k :=
    Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right hp (by omega))
  have ht := Height.inputTables (Matrix.of A) (Matrix.of B)
  unfold trialShape
  apply objectives
  intro x i
  apply ((hc h hs A B w x i).mono hm).checked
  · rw [FieldHeight.prepared_eq]
    exact review_bound R.q hr (Dummy.size_ge r n) (ht.1.dummy true x) hsr hb hv
  · rw [FieldHeight.prepared_eq]
    exact review_bound R.q hr (Dummy.size_ge r n) (ht.2.dummy false x) hsr hb hv

end WLMI.Setup
