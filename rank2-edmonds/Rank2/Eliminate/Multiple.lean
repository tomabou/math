import Rank2.Eliminate.Roots
import Rank2.Eliminate.Division

/-! Reduce for at most the dividend size. A vanishing remainder is
equivalent to divisibility, with no restriction on characteristic. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate.U
open Polynomial

def reduce (p : U) : ℕ → U → U
  | 0, q => q
  | t+1, q => if q.size < p.size then q else reduce p t (p.cancel q)

def zeros (p : U) : ℕ → Fml
  | 0 => .yes
  | i+1 => .and (zeros p i) (.eq (p.atD i) .zero)

def identicallyZero (p : U) : Fml := p.zeros p.size

def avoids (p q : U) : Fml :=
  let r := q.power (p.size - 1)
  .not (p.reduce r.size r).identicallyZero

variable {K : Type} [Field K] {x : ℕ → K} {p q : U}

theorem base (h : p.top.eval x ≠ 0) (hlt : q.size < p.size) :
    q.poly x = 0 ↔ p.poly x ∣ q.poly x := by
  refine ⟨fun e => e.symm ▸ dvd_zero _,fun hd => ?_⟩
  by_contra hn
  have he := natDegree_le_of_dvd hd hn
  rw [degree h] at he
  have := short hn
  omega

theorem divides (h : p.top.eval x ≠ 0) {t : ℕ} (ht : q.size ≤ t) :
    (p.reduce t q).poly x = 0 ↔ p.poly x ∣ q.poly x := by
  induction t generalizing q with
  | zero => simp [reduce,null (Nat.eq_zero_of_le_zero ht) (x:=x)]
  | succ t ih =>
    rw [reduce]
    split
    · exact base h (by assumption)
    · next he =>
      rw [ih (show (p.cancel q).size ≤ t by change q.size-1 ≤ t;omega)]
      have hc := congruent h (le_of_not_gt he)
      constructor
      · intro hd
        simpa using dvd_add hc hd
      · intro hd
        simpa using dvd_sub hd hc

variable [DecidableEq K]

theorem zeros_iff (p : U) (x : ℕ → K) (d : ℕ) :
    (p.zeros d).holds x ↔ ∀ i < d, (p.poly x).coeff i = 0 := by
  induction d with
  | zero => simp [zeros]
  | succ d ih =>
    rw [zeros,Fml.holds_and,ih,Fml.holds_eq,← coeff]
    rw [Nat.forall_lt_succ_right]
    rfl

theorem zero_iff : p.identicallyZero.holds x ↔ p.poly x = 0 := by
  rw [identicallyZero,zeros_iff]
  constructor
  · intro h
    apply Polynomial.ext
    intro i
    rw [coeff_zero]
    exact if he : i < p.size then h i he else gone (le_of_not_gt he)
  · intro he i _
    rw [he,coeff_zero]

theorem avoids_iff [IsAlgClosed K] (h : p.top.eval x ≠ 0) :
    (p.avoids q).holds x ↔ ∃ z, (p.poly x).eval z = 0 ∧ (q.poly x).eval z ≠ 0 := by
  simp only [avoids,Fml.holds_not,zero_iff,divides h le_rfl,
    poly_power,root_iff (nonzero h),degree h]

end Rank2.Synth.Eliminate.U
