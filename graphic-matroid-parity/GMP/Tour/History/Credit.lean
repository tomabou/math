import GMP.Tour.History.Prefix

/-!
# Prepaying construction at dyadic carries

At a level of span h, the potential contains one unit per date since
the last multiple of h. Thus every carry gets h units and every new
date contributes exactly one. Q bounds the number of pieces in a
one-step movement.
-/

namespace GMP.Tour.History

def rate (bits Q : ℕ) := Q*(91+96*bits)

def credit (bits Q t depth : ℕ) :=
  ∑ i ∈ Finset.range depth, (t%2^(i+1))*rate bits Q

def account (bits Q : ℕ) := 113+84*bits+rate bits Q

def budget (bits Q : ℕ) := 7+bits*account bits Q

theorem no_credit (bits Q depth : ℕ) : credit bits Q 0 depth = 0 := by simp [credit]

theorem credit_add (bits Q t j : ℕ) : credit bits Q t (j+1) = credit bits Q t j +
    (t%2^(j+1))*rate bits Q := Finset.sum_range_succ _ j

theorem mod_pay {t n : ℕ} (pos : 0 < n) :
    (t+1)%n + (if n ∣ t+1 then n else 0) = t%n+1 := by
  have lt := Nat.mod_lt t pos
  have eq : (t+1)%n = (t%n+1)%n := (Nat.mod_add_mod t n 1).symm
  simp only [Nat.dvd_iff_mod_eq_zero,eq]
  rcases (show t%n+1 ≤ n by omega).eq_or_lt with same|less
  · simp [same]
  rw [Nat.mod_eq_of_lt less,ite_eq_right (by omega : t%n+1 ≠ 0),Nat.add_zero]

theorem pay (bits Q t j price : ℕ)
    (bound : price ≤ 111+84*bits+(if 2^(j+1) ∣ t+1 then 2^(j+1) else 0)*rate bits Q) :
    price+2 + (t+1)%2^(j+1)*rate bits Q ≤ account bits Q + t%2^(j+1)*rate bits Q := by
  have eq := congrArg (· * rate bits Q) (mod_pay (t := t) (n := 2^(j+1)) (by positivity))
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at eq
  unfold account
  omega

theorem joined_price {n Q i bits price : ℕ} (bound : n ≤ 2^(i+1)*Q)
    (h : price ≤ 80+91*n+bits*(84+96*n)) :
    price ≤ 80+84*bits+2^(i+1)*rate bits Q := by
  calc
    _ ≤ 80+91*(2^(i+1)*Q)+bits*(84+96*(2^(i+1)*Q)) := by
      exact h.trans (by gcongr)
    _ = _ := by unfold rate; ring

end GMP.Tour.History
