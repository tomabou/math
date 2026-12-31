import Rank2.UniformMM.Check
import Rank2.UniformMM.Speed

/-! Rational exponents and integer certificate checking. The generator
and the test never need to represent real numbers. -/
set_option autoImplicit false
namespace Rank2.UniformMM

structure Request where
  a : ℕ
  b : ℕ
  c : ℕ
  s : ℕ
  den : ℕ
  pos : 0 < den

namespace Request

def Sufficient (R : Request) (B : Config) : Prop :=
  ∃ C, 0 < C ∧ Solves B C ((R.a:ℝ)/R.den) ((R.b:ℝ)/R.den)
    ((R.c:ℝ)/R.den) ((R.s:ℝ)/R.den)

def accept (R : Request) (B : Config) : Bool :=
  decide (2 ≤ B.d ∧ 0 < B.i ∧ 0 < B.j ∧ 0 < B.k ∧
    B.i*B.j ≤ B.r ∧ B.i*B.k ≤ B.r ∧ B.k*B.j ≤ B.r ∧
    B.d^R.a ≤ B.i^R.den ∧ B.d^R.b ≤ B.j^R.den ∧ B.d^R.c ≤ B.k^R.den ∧
    B.r^R.den < B.d^R.s ∧ check B.rules = true)

private theorem pow_div (a d t : ℕ) (ht : 0 < t) :
    ((d:ℝ)^((a:ℝ)/t))^t = (d:ℝ)^a := by
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast]

theorem side_iff (a d i t : ℕ) (ht : 0 < t) :
    MM.side d ((a:ℝ)/t) ≤ i ↔ d^a ≤ i^t := by
  rw [MM.side, Nat.ceil_le, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) ht.ne',
    pow_div a d t ht]
  exact_mod_cast Iff.rfl

theorem price_iff (s d r t : ℕ) (ht : 0 < t) :
    (r:ℝ) < (d:ℝ)^((s:ℝ)/t) ↔ r^t < d^s := by
  rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) ht.ne', pow_div s d t ht]
  exact_mod_cast Iff.rfl


theorem sound {R : Request} {B : Config} (hb : R.accept B) : R.Sufficient B := by
  rcases B with ⟨d,i,j,k,r,T⟩
  simp only [accept, decide_eq_true_eq] at hb
  obtain ⟨hd,hx,hy,hz,hij,hik,hkj,hi,hj,hk,hr,hT⟩ := hb
  have hp := fixed_formula (formula T hT)
    (a := (R.a:ℝ)/R.den) (b := (R.b:ℝ)/R.den) (c := (R.c:ℝ)/R.den)
    (s := (R.s:ℝ)/R.den) (by positivity) (by positivity) (by positivity)
    hd ((side_iff _ _ _ _ R.pos).mpr hi) ((side_iff _ _ _ _ R.pos).mpr hj)
    ((side_iff _ _ _ _ R.pos).mpr hk) ⟨hx,hy,hz,hij,hik,hkj⟩
    ((price_iff _ _ _ _ R.pos).mpr hr)
  unfold config at hp
  rw [freeze_formula] at hp
  exact hp

end Request
end Rank2.UniformMM
