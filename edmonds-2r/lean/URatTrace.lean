import RatTrace
import UCore

/-! # Rational bit bounds for the uniform controller

The assertions follow the addresses and branches actually selected during
execution. For each gate they describe the unreduced integer arithmetic,
the Euclidean reduction, and the reduced value written to the tape.
A bound on the initial tape and on the measured peak also bounds every
entry of the final tape.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

namespace Tape

def HtBound (s : Tape ℚ) (D : ℕ) : Prop :=
  ∀ i : Fin s.data.size, ht s.data[i.val] ≤ D

namespace HtBound
variable {s : Tape ℚ} {D : ℕ}

theorem read (h : s.HtBound D) (a : Slot) (valid : s.valid a) : ht (s.read a) ≤ D := by
  cases a with
  | zero => exact ratBits.zero.le.trans (Nat.zero_le _)
  | one => exact ratBits.one.le.trans (Nat.zero_le _)
  | cell i =>
    change i < s.data.size at valid
    simpa only [Tape.read,Array.getElem?_eq_getElem valid,Option.getD_some] using h ⟨i,valid⟩

theorem push (h : s.HtBound D) {z : ℚ} (hz : ht z ≤ D) : (s.push z).HtBound D := by
  rintro ⟨i,hi⟩
  simp only [Tape.push,Array.size_push] at hi
  change ht (s.data.push z)[i] ≤ D
  by_cases lt : i < s.data.size
  · rw [Array.getElem_push_lt lt]
    exact h ⟨i,lt⟩
  · have eq : i = s.data.size := by omega
    subst i
    rw [Array.getElem_push_eq]
    exact hz

end HtBound
end Tape

namespace Job
variable {α : Type}

/-- All four products, the actual unreduced integers and the Euclidean
algorithm are covered by TempBound. The last two equalities identify
the exact divisions producing the reduced answer. -/
structure GateBits (op : Gate) (x y : ℚ) (D : ℕ) : Prop where
  safe : op = .div → y ≠ 0
  left : ratBinarySize x ≤ 2*D+3
  right : ratBinarySize y ≤ 2*D+3
  result : ratBinarySize (op.eval x y) ≤ 2*D+3
  temporary : op.TempBound x y D
  denominator : op.rawDen x y ≠ 0
  reduced :
    let n := op.rawNum x y
    let d := op.rawDen x y
    0 < d.gcd n ∧ (op.eval x y).num = d.sign * n / (d.gcd n : ℤ) ∧
      (op.eval x y).den = d.natAbs / d.gcd n

/-- Valid reads, legal arithmetic and bit bounds along the executed path. -/
def BitSafe : Job α → Tape ℚ → ℕ → Prop
  | .ret _, _, _ => True
  | .gate op a b k, s, D =>
    let x := s.read a
    let y := s.read b
    s.valid a ∧ s.valid b ∧ GateBits op x y D ∧
      BitSafe (k s.next) (s.push (op.eval x y)) D
  | .test a k, s, D =>
    s.valid a ∧ ratBinarySize (s.read a) ≤ 2*D+3 ∧
      BitSafe (k (decide (s.read a = 0))) s D
  | .advance k, s, D => BitSafe (k ()) s D

theorem bits (p : Job α) (s : Tape ℚ) {D : ℕ}
    (h : ∀ i : Fin s.data.size, ht s.data[i.val] ≤ D)
    (safe : (p.run s).safe) (peak : (p.run s).peak ≤ D) : p.BitSafe s D := by
  change s.HtBound D at h
  induction p generalizing s with
  | ret => trivial
  | gate op a b k ih =>
    rw [BitSafe]
    rw [run] at safe peak
    obtain ⟨⟨ha,hb,nz⟩,next⟩ := safe
    obtain ⟨hz,rest⟩ := max_le_iff.mp peak
    have hx := h.read a ha
    have hy := h.read b hb
    exact ⟨ha,hb,
      ⟨nz,RatTrace.binary hx,RatTrace.binary hy,RatTrace.binary hz,
        op.temp_bound hx hy,op.raw_den_ne_zero _ _ nz,op.reduced _ _ nz⟩,
      ih _ _ next rest (h.push hz)⟩
  | test a k ih =>
    rw [BitSafe]
    rw [run] at safe peak
    obtain ⟨ha,next⟩ := safe
    exact ⟨ha,RatTrace.binary (h.read a ha),ih _ _ next (max_le_iff.mp peak).2 h⟩
  | advance k ih =>
    rw [BitSafe]
    rw [run] at safe peak
    exact ih () s safe.2 (max_le_iff.mp peak).2 h

theorem final_height (p : Job α) (s : Tape ℚ) {D : ℕ} (h : s.HtBound D)
    (peak : (p.run s).peak ≤ D) : (p.run s).tape.HtBound D := by
  induction p generalizing s with
  | ret => exact h
  | gate op a b k ih =>
    rw [run] at peak ⊢
    obtain ⟨hz,rest⟩ := max_le_iff.mp peak
    exact ih _ _ (h.push hz) rest
  | test a k ih =>
    rw [run] at peak ⊢
    exact ih _ _ h (max_le_iff.mp peak).2
  | advance k ih =>
    rw [run] at peak ⊢
    exact ih () s h (max_le_iff.mp peak).2

/-- The final tape contains the input and all arithmetic results. -/
theorem final_bits (p : Job α) (s : Tape ℚ) {D : ℕ}
    (h : ∀ i : Fin s.data.size, ht s.data[i.val] ≤ D)
    (peak : (p.run s).peak ≤ D) :
    ∀ i : Fin (p.run s).tape.data.size, ratBinarySize (p.run s).tape.data[i.val] ≤ 2*D+3 :=
  fun i => RatTrace.binary (p.final_height s h peak i)

/-- The same bound applies to every valid scalar address, including
the two literal slots. -/
theorem final_read_bits (p : Job α) (s : Tape ℚ) {D : ℕ}
    (h : ∀ i : Fin s.data.size, ht s.data[i.val] ≤ D)
    (peak : (p.run s).peak ≤ D) (a : Slot) (valid : (p.run s).tape.valid a) :
    ratBinarySize ((p.run s).tape.read a) ≤ 2*D+3 :=
  RatTrace.binary ((p.final_height s h peak).read a valid)

end Job
end SymbolicRank.Uniform
