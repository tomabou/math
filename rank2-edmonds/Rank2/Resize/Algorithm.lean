import Rank2.Resize.Fee
import Rank2.Resize.Bits
import Rank2.UniformDense.Generic

/-! The same metered algorithm on either explicit input convention. -/
set_option autoImplicit false
namespace Rank2.Resize
open UniformMM Polynomial RightBasis Audit.Dense
open Synth (Answers)
variable {n p m b C : ℕ} {K : Type} [Field K] [DecidableEq K]
    {B : Config} {D E s : ℝ} {full : Bool}

abbrev Core := ∀ K : Type, [Field K] → [DecidableEq K] → (K → ℕ) → Kernel K
abbrev Algorithm := ∀ K : Type, [Field K] → [DecidableEq K] → (K → ℕ) →
  ∀ {n p m : ℕ}, Data n p m K → Run (ℕ × Support m)

def applyCore (B : Config) (f : Core) : Algorithm :=
  fun K _ _ h _ _ _ a => run B h a (f K h)

def dense (A : Algorithm) (h : K → ℕ) (a : Buffers n p m K) : Run (ℕ × Support m) :=
  UniformDense.fromBuffers (A K h) h a

abbrev Rate := ℕ → ℕ → ℕ → ℝ

/-- A numerical bound uniform over all inputs and all fields. -/
def Verified (A : Algorithm) (full : Bool) (T : Rate) : Prop :=
  ∃ P : ℕ[X], ∀ n p m : ℕ, ∃ w : ℕ, (w:ℝ) ≤ T n p m ∧
    (∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (a : Data n p m K),
      Answers full a (A K (height g) a) w) ∧
    (∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (a : Buffers n p m K),
      Promise 2 a →
      Ordered full a (dense A (height g) a).val ∧
        (dense A (height g) a).work ≤ UniformDense.budget n p m + w) ∧
    (∀ a : Data n p m ℚ, (A ℚ bits a).peak ≤ P.eval (inputLength a)) ∧
    (∀ a : Buffers n p m ℚ, Promise 2 a →
      (dense A bits a).peak ≤ (Audit.Dense.wrap P).eval (length a))

def Rated (f : Core) (full : Bool) (T : ℕ → ℝ) : Prop :=
  ∃ Q : ℕ[X], ∀ d : ℕ, ∃ w : ℕ, (w:ℝ) ≤ T d ∧
    (∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K)
      (a : UniformPre.Reduced d K), Answers full a (f K (height g) d a) w) ∧
    ∀ a : UniformPre.Reduced d ℚ, (f ℚ bits d a).peak ≤ Q.eval (inputLength a)


theorem Valid.verify (hv : Valid B C D E s) {T : ℕ → ℝ} {U : Rate} {f : Core}
    (hf : Rated f full T) (hu : ∀ n p m, T (RightBasis.size n p m) +
      factor D E s*front s n p m ≤ U n p m) :
    Verified (applyCore B f) full U := by
  obtain ⟨Q,hQ⟩ := hf
  obtain ⟨P,hP⟩ := hv.polynomial Q
  refine ⟨P,fun n p m => ?_⟩
  obtain ⟨w,hw,hf,hq⟩ := hQ (RightBasis.size n p m)
  let A := applyCore B f
  have H (L : Type) [Field L] [DecidableEq L] (g : Gauge L) (a : Data n p m L) :
      Answers full a (A L (height g) a) (w+fee D E s n p m) :=
    hv.sound g a (f L (height g)) (hf L g)
  have H' (a : Data n p m ℚ) : (A ℚ bits a).peak ≤ P.eval (inputLength a) :=
    hP n p m a (f ℚ bits) hq
  refine ⟨w+fee D E s n p m,?_,H,?_,H',?_⟩
  · rw [Nat.cast_add]
    exact (add_le_add hw (hv.fee_le n p m)).trans (hu n p m)
  · exact fun L _ _ g _ hp => UniformDense.fromBuffers_ok (h:=height g) hp (H L g)
  · exact fun _ hp => UniformDense.fromBuffers_peak hp H'

end Rank2.Resize

