import Mathlib.Algebra.Ring.Int.Defs
import Rank2.Synth.Language
import Mathlib.Algebra.CharP.Defs

/-!
Evaluation at the zero tuple by integer arithmetic.

The parameter n is a characteristic. Denominators are kept nonzero in
that characteristic, including when inversion is applied to zero. No
choice of field elements or reduction to lowest terms is required.
-/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate.Ground

def reciprocal (n : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
  if (n : ℤ) ∣ x.1 then (0,1) else (x.2,x.1)

def value (n : ℕ) : Tm → ℤ × ℤ
  | .var _ | .zero => (0,1)
  | .one => (1,1)
  | .neg t =>
    let x := value n t
    (-x.1,x.2)
  | .add s t =>
    let x := value n s
    let y := value n t
    (x.1*y.2 + x.2*y.1,x.2*y.2)
  | .mul s t =>
    let x := value n s
    let y := value n t
    (x.1*y.1,x.2*y.2)
  | .inv t => reciprocal n (value n t)

def difference (n : ℕ) (s t : Tm) : ℤ :=
  let x := value n s
  let y := value n t
  x.1*y.2 - y.1*x.2

def same (n : ℕ) (s t : Tm) : Bool :=
  decide ((n : ℤ) ∣ difference n s t)

variable (K : Type) [Field K] (n : ℕ) [CharP K n]

theorem value_ok (s : Tm) :
    ((value n s).2 : K) ≠ 0 ∧
      s.eval (fun _ => (0 : K)) = ((value n s).1 : K) / ((value n s).2 : K) := by
  induction s with
  | var | zero | one => simp [value,Tm.eval]
  | neg t ht =>
    simp only [value,Tm.eval,Int.cast_neg,ht.2,neg_div]
    exact ⟨ht.1,trivial⟩
  | add s t hs ht =>
    simp only [value,Tm.eval,Int.cast_add,Int.cast_mul,hs.2,ht.2]
    exact ⟨mul_ne_zero hs.1 ht.1,div_add_div _ _ hs.1 ht.1⟩
  | mul s t hs ht =>
    simp only [value,Tm.eval,Int.cast_mul,hs.2,ht.2]
    exact ⟨mul_ne_zero hs.1 ht.1,div_mul_div_comm ..⟩
  | inv t ht =>
    simp only [value,Tm.eval,ht.2,reciprocal]
    split
    next he => simp [(CharP.intCast_eq_zero_iff K n _).mpr he]
    next he => exact ⟨mt (CharP.intCast_eq_zero_iff K n _).mp he,inv_div ..⟩

variable [DecidableEq K]

theorem same_ok : same n = theory (fun _ => (0 : K)) := by
  funext s t
  obtain ⟨hs,hs'⟩ := value_ok K n s
  obtain ⟨ht,ht'⟩ := value_ok K n t
  apply Bool.eq_iff_iff.mpr
  simp only [same,theory,decide_eq_true_iff,← CharP.intCast_eq_zero_iff K n,
    difference,Int.cast_sub,Int.cast_mul,sub_eq_zero,hs',ht',div_eq_div_iff hs ht]

theorem eval_ok (p : Fml) : p.eval (same n) = true ↔ p.holds (fun _ => (0 : K)) := by
  rw [same_ok K n]
  rfl

end Rank2.Synth.Eliminate.Ground
