import Rank2.Eliminate.Series
import Rank2.Eliminate.Fold

/-! Evaluate each coefficient once before the next Euclidean or
convolution step. Strip only coefficients proved identically zero. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate.U
open Polynomial

def capture (p : U) : U :=
  let a := Array.ofFn fun i : Fin p.size => Fold.term (p.term i)
  ⟨p.size,fun i => a[i]?.getD .zero⟩

def endPos (f : ℕ → Tm) : ℕ → ℕ
  | 0 => 0
  | n+1 => if f n = .zero then endPos f n else n+1

def compress (p : U) : U :=
  let r := p.capture
  ⟨endPos r.term r.size,r.term⟩

theorem endPos_ok (f : ℕ → Tm) (n i : ℕ) (hi : endPos f n ≤ i) (hb : i < n) :
    f i = .zero := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [endPos] at hi
    split at hi
    · rcases (Nat.le_of_lt_succ hb).eq_or_lt with rfl|ht
      · assumption
      · exact ih hi ht
    · omega

variable {K : Type} [Field K]

@[simp] theorem capture_size (p : U) : p.capture.size = p.size := rfl

theorem capture_eval (x : ℕ → K) (p : U) (i : ℕ) :
    (p.capture.term i).eval x = (p.poly x).coeff i := by
  rw [coeff]
  simp only [capture,atD,Array.getElem?_ofFn]
  split <;> simp

@[simp] theorem poly_capture (x : ℕ → K) (p : U) :
    p.capture.poly x = p.poly x :=
  pack (capture_eval x p) (fun _ h => gone h)

@[simp] theorem poly_compress (x : ℕ → K) (p : U) :
    p.compress.poly x = p.poly x := by
  refine pack (capture_eval x p) ?_
  intro i hi
  by_cases h : i < p.size
  · rw [← capture_eval,endPos_ok _ _ _ hi (show i < p.capture.size from h)]
    rfl
  exact gone (by omega)

end Rank2.Synth.Eliminate.U
