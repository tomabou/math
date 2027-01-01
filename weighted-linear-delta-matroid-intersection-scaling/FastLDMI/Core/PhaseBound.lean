import FastLDMI.Core.Phase

/-!
# Integer form of the harmonic and square-root bounds

One harmonic charge is ordered by the number of remaining successful
augmentations. The second is ordered by the increasing shortest length.
No rounding of real square roots is implicit.
-/
open LDMI LDMI.Adaptive
namespace FastLDMI.Phase
variable {p : Phase} {R M k L t j : ℕ} {xs : List Phase}

theorem total_bill (xs : List Phase) : total bill xs = total flips xs + total gains xs := by
  induction xs with
  | nil => simp
  | cons p xs ih => simp only [cons,ih,bill,flips,Nat.mul_add,Nat.mul_one]; omega

namespace Profile
variable (h : Profile R M k xs)
include h

theorem spend : Bill R (total gains xs) (total flips xs) := by
  induction h with
  | nil => exact .empty _
  | @step p b ps pos _ width _ ih =>
    rw [cons,cons,Nat.add_comm p.flips]
    apply Bill.step ih (Nat.lt_add_of_pos_left pos)
    have m := Nat.mul_le_mul_left p.gains width
    unfold flips
    grind only

theorem bound_flips (height : total gains xs < 2^L) :
    total flips xs ≤ 2*(L+1)*R := harmonic h.spend L height

theorem count : xs.length ≤ total root xs ∧ total root xs ≤ total gains xs := by
  induction h with
  | nil => simp
  | @step p b ps pos _ _ _ ih =>
    have x := Nat.sqrt_pos.mpr pos
    have y := Nat.sqrt_le_self p.gains
    simp only [List.length_cons,cons,root] at *
    omega
end Profile

def remainder (m : ℕ) (p : Phase) := m*p.root - p.bill

theorem one (p : Phase) (m : ℕ) : (p.len+1)*remainder m p ≤ m*m := by
  have r : p.root*p.root ≤ p.gains := Nat.sqrt_le _
  by_cases h : (p.len+1)*p.root ≤ m
  · have x := Nat.mul_le_mul_left m h
    have y := Nat.mul_le_mul_left (p.len+1) (Nat.sub_le (m*p.root) p.bill)
    unfold remainder
    grind only
  · have x := Nat.mul_le_mul_right p.root (le_of_not_ge h)
    have y := Nat.mul_le_mul_left (p.len+1) r
    have z : m*p.root ≤ p.bill := by unfold bill; grind only
    simp [remainder,Nat.sub_eq_zero_of_le z]

theorem no_extra (p : Phase) {m : ℕ} (big : m ≤ p.len) : remainder m p = 0 := by
  have x := Nat.sqrt_le_self p.gains
  have y := Nat.mul_le_mul big x
  apply Nat.sub_eq_zero_of_le
  unfold bill root
  rw [Nat.mul_comm p.gains]
  exact y.trans (Nat.mul_le_mul_right _ (by omega))


namespace Profile
variable (h : Profile R M k xs)
include h

theorem increasing (limit : t ≤ M) {x : ℕ}
    (prev : Bill (t*t) (min k t) x) :
    ∃ j ≤ t, Bill (t*t) j (x + total (remainder t) xs) := by
  induction h generalizing x with
  | nil => exact ⟨_,min_le_right _ _,by simpa using prev⟩
  | @step p b ps pos le width more ih =>
    rw [cons,← Nat.add_assoc]
    apply ih
    by_cases small : p.len < t
    · rw [if_pos (small.trans_le limit),min_eq_left small]
      apply Bill.step prev (by omega)
      have a := Nat.mul_le_mul_right (t*t) (le_trans (min_le_left b t) le)
      have c := one p t
      rw [Nat.add_mul _ _ (t*t),Nat.one_mul]
      omega
    · have big : t ≤ p.len := le_of_not_gt small
      rw [no_extra _ big,Nat.add_zero, min_eq_right (by split <;> omega)]
      rcases (min_le_right b t).eq_or_lt with eq | lt
      · rwa [eq] at prev
      · have v : Bill (t*t) t (x+0) :=
          .step prev lt (by simpa using Nat.mul_le_mul_right (t*t) lt.le)
        exact v

theorem split_cost (t : ℕ) :
    t*total root xs ≤ total bill xs + total (remainder t) xs := by
  induction h with
  | nil => simp
  | step _ _ _ _ ih =>
    simp only [cons,Nat.mul_add]
    unfold remainder at *
    omega

theorem roots (limit : t ≤ M) (height : t < 2^L) :
    t * total root xs ≤ total flips xs + total gains xs + 2*(L+1)*(t*t) := by
  obtain ⟨j,small,s⟩ := h.increasing limit (Bill.empty _)
  have b := harmonic s L (lt_of_le_of_lt small height)
  have c := h.split_cost t
  rw [total_bill] at c
  omega

theorem work (hg : total gains xs < 2^L) (ht : t < 2^L) (pos : 0 < t) (limit : t ≤ M)
    (size : R + total gains xs ≤ t*t) :
    total root xs ≤ 4*(L+1)*t := by
  have e := h.roots limit ht
  have c := h.bound_flips hg
  have z := Nat.mul_le_mul_left (2*(L+1)) size
  have w : total gains xs ≤ 2*(L+1)*total gains xs :=
    Nat.le_mul_of_pos_left _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  grind only

end Profile
end FastLDMI.Phase
