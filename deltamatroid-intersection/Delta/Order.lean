module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Orders in K[z]. We never convert the order of zero to a natural number. -/
@[expose] public section

namespace Delta
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {a b c p q : K[X]} {r : ℕ}

abbrev ord (p : K[X]) := p.trailingDegree

theorem ord_ne_top : ord p ≠ ⊤ ↔ p ≠ 0 := trailingDegree_eq_top.not

theorem low : ↑r ≤ ord p ↔ X ^ r ∣ p := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h i hi
    exact coeff_eq_zero_of_lt_trailingDegree (lt_of_lt_of_le (by exact_mod_cast hi) h)
  · intro h
    by_cases hp : p = 0
    · simp [hp, ord]
    rw [ord, trailingDegree_eq_natTrailingDegree hp, Nat.cast_le]
    exact le_of_not_gt fun hl => coeff_natTrailingDegree_ne_zero.mpr hp (h _ hl)

theorem coeff_at (h : ↑r ≤ ord p) : p.coeff r ≠ 0 ↔ ord p = ↑r := by
  constructor
  · exact fun hn => le_antisymm (trailingDegree_le_of_ne_zero hn) h
  · intro he
    have hp := ord_ne_top.mp (he ▸ ENat.natCast_ne_top r)
    rw [ord, trailingDegree_eq_iff_natTrailingDegree_eq hp] at he
    rw [← he]
    exact coeff_natTrailingDegree_ne_zero.mpr hp

theorem coeff_prod (hp : ↑r ≤ ord p) (hq : ↑r ≤ ord q) :
    (p * q).coeff (r + r) = p.coeff r * q.coeff r := by
  obtain ⟨p, rfl⟩ := low.mp hp
  obtain ⟨q, rfl⟩ := low.mp hq
  rw [show X ^ r * p * (X ^ r * q) = X ^ (r+r) * (p*q) by ring]
  have shift (t : K[X]) (d : ℕ) : (X ^ d * t).coeff d = t.eval 0 := by
    simpa [coeff_zero_eq_eval_zero] using coeff_X_pow_mul t d 0
  rw [shift, shift, shift, eval_mul]

theorem low_add (hp : ↑r ≤ ord p) (hq : ↑r ≤ ord q) : ↑r ≤ ord (p + q) :=
  low.mpr (dvd_add (low.mp hp) (low.mp hq))

theorem low_right (h : ↑r ≤ ord p) (t : K[X]) : ↑r ≤ ord (p*t) :=
  low.mpr (dvd_mul_of_dvd_left (low.mp h) _)

theorem disc_low (hd : b ^ 2 = 4 * a * c) (ha : ↑r ≤ ord a) (hc : ↑r ≤ ord c) :
    ↑r ≤ ord b := by
  have hh : (r : ℕ∞) + r ≤ ord b + ord b := by
    rw [← trailingDegree_mul, ← pow_two, hd, mul_assoc, trailingDegree_mul,
      trailingDegree_mul]
    exact (add_le_add ha hc).trans (le_add_self)
  by_contra! hb
  have hn : ord b ≠ ⊤ := (hb.trans (ENat.natCast_lt_top r)).ne
  exact not_lt_of_ge hh (((ENat.add_lt_add_iff_left hn).mpr hb).trans
    ((ENat.add_lt_add_iff_right (ENat.natCast_ne_top r)).mpr hb))

theorem disc_coeff (hd : b ^ 2 = 4 * a * c) (ha : ↑r ≤ ord a) (hc : ↑r ≤ ord c) :
    (b.coeff r) ^ 2 = 4 * (a.coeff r) * (c.coeff r) := by
  have hb := disc_low hd ha hc
  rw [pow_two, ← coeff_prod hb hb, ← pow_two, hd, mul_assoc, mul_assoc (4 : K), ← coeff_prod ha hc,
    ← C_ofNat (R := K) 4, coeff_C_mul]

/-- One of the two diagonal choices does at least as well as the mixed pair. -/
theorem disc_step (hd : b ^ 2 = 4 * a * c) (t : K[X]) :
    min (ord a) (ord (c*t^2)) ≤ ord (a + b*t + c*t^2) := by
  by_contra! h
  let p := a + b*t + c*t^2
  have hp : p ≠ 0 := ord_ne_top.mp (ne_top_of_lt h)
  obtain ⟨ha, hc⟩ := lt_min_iff.mp h
  let d := p.natTrailingDegree
  have hlt : ord p < (↑(d+1) : ℕ∞) := by
    rw [ord, trailingDegree_eq_natTrailingDegree hp]
    exact_mod_cast Nat.lt_succ_self d
  have next {f : K[X]} (hf : ord p < ord f) : ↑(d+1) ≤ ord f := by
    by_cases hz : f = 0
    · simp [hz, ord]
    rw [ord, ord, trailingDegree_eq_natTrailingDegree hp,
        trailingDegree_eq_natTrailingDegree hz, Nat.cast_lt] at hf
    rw [ord, trailingDegree_eq_natTrailingDegree hz, Nat.cast_le]
    exact hf
  have hm : (b*t)^2 = 4*a*(c*t^2) := by rw [mul_pow, hd, mul_assoc (4*a)]
  exact not_le.mpr hlt (low_add (low_add (next ha) (disc_low hm (next ha) (next hc))) (next hc))

theorem disc_unique {A B C u v : K} (hd : B^2 = 4*A*C) (hn : A ≠ 0 ∨ C ≠ 0)
    (hu : A + B*u + C*u^2 = 0) (hv : A + B*v + C*v^2 = 0) : u = v := by
  by_contra h
  have hb : B + C*(u+v) = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(B+C*(u+v)) = 0 by linear_combination hu - hv)).resolve_left
    exact sub_ne_zero.mpr h
  have ha : A = C*u*v := by linear_combination hu - u*hb
  have hsq : (C*(u-v))^2 = 0 := by
    rw [ha, eq_neg_of_add_eq_zero_left hb] at hd
    linear_combination hd
  have hc := (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_right (sub_ne_zero.mpr h)
  simp [ha, hc] at hn

theorem bad_unique (hd : b^2 = 4*a*c) (ha : ↑r ≤ ord a) (hc : ↑r ≤ ord c)
    (hn : ord a = ↑r ∨ ord c = ↑r) {u v : K}
    (hu : ord (a + b*C u + c*(C u)^2) ≠ ↑r)
    (hv : ord (a + b*C v + c*(C v)^2) ≠ ↑r) : u = v := by
  have bad (t : K) (ht : ord (a + b*C t + c*(C t)^2) ≠ ↑r) :
      a.coeff r + b.coeff r * t + c.coeff r * t^2 = 0 := by
    have hlow := low_add (low_add ha (low_right (disc_low hd ha hc) (C t))) (low_right hc (C t ^ 2))
    have h := not_ne_iff.mp (mt (coeff_at hlow).mp ht)
    rwa [coeff_add, coeff_add, coeff_mul_C, ← C_pow, coeff_mul_C] at h
  exact disc_unique (disc_coeff hd ha hc)
    (hn.imp (coeff_at ha).mpr (coeff_at hc).mpr) (bad _ hu) (bad _ hv)

end
end Delta
