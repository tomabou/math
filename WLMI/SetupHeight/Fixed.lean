import WLMI.SetupHeight.Bounds
import WLMI.History.Doubling

/-! # A uniform linear estimate in the encoding length at each fixed shape -/
noncomputable section
namespace WLMI.Setup
open WeightBits History Twin
variable {r n D T k : ℕ} {p : Compiler}

theorem fixed_shape (A B : Tab ℚ r n) (w : Fin n → ℚ)
    (ξ : Tape p r n) (hs : SetupPeak p r n k)
    (ht : (run p (input A B w) ξ).2 ≤ T) :
    History.Short p (input A B w) ξ ((k+inputBits A B w+2) * 2^T) := by
  have h : k ≤ (k+inputBits A B w+2) * 2^T :=
    (show k ≤ k+inputBits A B w+2 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hm := Nat.pow_le_pow_right (n:=2) (by decide) h
  refine ⟨fun a ha => (hs.1 a ha).trans hm,hs.2.1.trans hm,hs.2.2.mono h,?_⟩
  apply doubling (WeightBits.initial k w) (History.start k A B)
    (start_good k A B w _ ξ) (start_fields k A B w _ ξ) hs.2.2
  · unfold WeightBits.initial inputBits
    dsimp
    omega
  · unfold History.start inputBits
    dsimp
    omega
  · rw [body_cost] at ht
    have h' : (body p (input A B w) ξ).erase.eval.2 ≤ T := by omega
    rw [body,erase_observe] at h'
    exact h'

def LinearAt (p : Compiler) (r n a : ℕ) :=
  ∀ (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    History.Short p (input A B w) ξ (a * inputBits A B w)

theorem linearAt (hs : SetupPeak p r n k)
    (ht : ∀ (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ T) :
    LinearAt p r n ((k+3)*2^T) := by
  intro A B w ξ
  apply (fixed_shape A B w ξ hs (ht A B w ξ)).mono
  have hb : 1 ≤ inputBits A B w := by unfold inputBits; omega
  have hc : k+inputBits A B w+2 ≤ (k+3)*inputBits A B w := by
    have := Nat.le_mul_of_pos_right k hb
    rw [Nat.add_mul]
    omega
  exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)

def LinearFamily (p : Compiler) (D : ℕ) :=
  ∃ M e, ∀ r n, LinearAt p r n ((M*(1+r+n)^e+3)*2^(D * max 1 n * (max 1 r)^3))

theorem linear_family
    (hs : ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M * (1+r+n)^e))
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3) :
    LinearFamily p D := by
  obtain ⟨M,e,h⟩ := hs
  exact ⟨M,e,fun r n => linearAt (h r n) (ht r n)⟩

end WLMI.Setup
