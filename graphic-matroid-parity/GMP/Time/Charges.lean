import GMP.Time.Contracts

/-!
# Local costs summed within each regime
-/

namespace GMP.Time

noncomputable section

open Finset

/-- A common majorant for the three short ranges, before absorbing
the fixed power of the logarithm. -/
def shortScale (n m c : ℕ) : ℝ :=
  ((m : ℝ) * W n ^ (c+1)) * (scale n cutoff * W n) * scale n (1/4096)

/-- A uniform coefficient for the unpacked and packed local costs. -/
def NearCoefficient (c : ℕ) (Q : ℝ) : Prop :=
  ∀ {n m ℓ : ℕ}, 0 < n → n ≤ 4*m → scale n cutoff ≤ (ℓ : ℝ) →
    (ℓ : ℝ) ≤ Real.sqrt n →
    qUnit n m c ℓ ≤ Q * ((m:ℝ) * W n) * ((band n ℓ : ℝ)+1)^c

theorem shortScale_le (c : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n m : ℕ}, 0 < n → shortScale n m c ≤ D * core n m := by
  obtain ⟨D,hD,h⟩ := absorb (c+1) (by norm_num : (0:ℝ) < 1/2000 - 1/4096)
  refine ⟨D,hD,?_⟩
  intro n m hn
  have h0 := mul_nonneg (scale_nonneg n cutoff) (W_nonneg n)
  have h1 := scale_nonneg n (1/4096)
  unfold shortScale core
  calc
    _ ≤ ((m:ℝ) * (D * scale n (1/2000 - 1/4096))) * (scale n cutoff * W n) *
        scale n (1/4096) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h n hn) (Nat.cast_nonneg _)) h0) h1
    _ = D * ((m : ℝ) * W n *
        (scale n (1/2000 - 1/4096) * scale n (1/4096) * scale n cutoff)) := by ring
    _ = _ := by
      rw [scale_mul hn,scale_mul hn,
        show (1:ℝ)/2000 - 1/4096 + 1/4096 + cutoff = 1/2 by norm_num [cutoff], scale_sqrt]

namespace Contracts

variable {n m c : ℕ} {C : ℝ} {t : Trace n} (p : Contracts t m c C) {A : Finset ℕ}

/-- Sum of the measured work on a chosen finite set of lengths. -/
def cost (A : Finset ℕ) : ℝ := ∑ i ∈ A, (p.steps i : ℝ)

private theorem weighted (hC : 0 ≤ C) {U T : ℝ} {F V : ℕ → ℝ}
    (hU : 0 ≤ U) (hprice : ∀ i ∈ A, (p.steps i : ℝ) ≤ C * (t.tables i).length * V i)
    (hunit : ∀ i ∈ A, V i ≤ U * F i)
    (hcount : ∑ i ∈ A, ((t.tables i).length : ℝ) * F i ≤ T) :
    p.cost A ≤ C * U * T := by
  unfold cost
  calc
    _ ≤ ∑ i ∈ A, C * U * (((t.tables i).length : ℝ) * F i) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ _ := hprice i hi
        _ ≤ C * (t.tables i).length * (U * F i) :=
          mul_le_mul_of_nonneg_left (hunit i hi) (by positivity)
        _ = _ := by ring
    _ = C * U * ∑ i ∈ A, ((t.tables i).length : ℝ) * F i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)

private theorem jcharge (hC : 0 ≤ C) (hn : 0 < n) (hm : n ≤ 4*m)
    (hpos : ∀ i ∈ A, 0 < i) (hX : ∀ i ∈ A, (i : ℝ) ≤ Real.sqrt n)
    {a b : ℝ} (hb : 0 ≤ b) (hab : a*b = 1)
    (hprice : ∀ i ∈ A, (p.steps i : ℝ) ≤ C * (t.tables i).length * jUnit n m c i a b)
    (hcount : ∑ i ∈ A, ((t.tables i).length : ℝ) ≤ 8 * scale n cutoff * W n) :
    p.cost A ≤ 112 * C * shortScale n m c := by
  have hw := W_nonneg n
  have hz := scale_nonneg n (1/4096)
  calc
    _ ≤ C * (14 * ((m:ℝ) * scale n (1/4096) * W n ^ (c+1))) * (8 * scale n cutoff * W n) := by
      apply p.weighted (V := fun i => jUnit n m c i a b) (F := fun _ => 1)
        hC (by positivity) hprice
      · intro i hi
        rw [mul_one]
        exact jUnit_le c hn hm (hpos i hi) (hX i hi) hb hab
      · simpa only [mul_one] using hcount
    _ = _ := by unfold shortScale; ring

theorem sum_h1 (hC : 0 ≤ C) (hn : 0 < n) (hm : n ≤ 4*m)
    (hpos : ∀ i ∈ A, 0 < i) (hX : ∀ i ∈ A, (i : ℝ) ≤ scale n (1/8)) :
    p.cost A ≤ 40 * C * shortScale n m c := by
  have hs := fun i hi => p.h1 i (hpos i hi) (hX i hi)
  have hw := W_nonneg n
  calc
    _ ≤ C * (10 * ((m:ℝ) * W n ^ (c+1))) * (4 * scale n cutoff * W n) := by
      apply p.weighted (V := hUnit n m c) (F := fun i => (i:ℝ) * scale n (1/64)) hC
        (by positivity) (fun i hi => (hs i hi).2)
      · intro i hi
        apply hUnit_le c hn hm (hpos i hi)
        rw [← scale_sqrt]
        exact (hX i hi).trans (scale_mono hn (by norm_num))
      · exact t.sum_h1 hn hpos hX (fun i hi => (hs i hi).1)
    _ ≤ C * (10 * ((m:ℝ) * W n ^ (c+1))) * (4 * scale n cutoff * W n) * scale n (1/4096) := by
      have := scale_nonneg n cutoff
      exact le_mul_of_one_le_right (by positivity) (scale_ge_one hn (by norm_num))
    _ = _ := by unfold shortScale; ring

theorem sum_j2 (hC : 0 ≤ C) (hn : 0 < n) (hm : n ≤ 4*m)
    (hpos : ∀ i ∈ A, 0 < i) (hA : ∀ i ∈ A, scale n (1/8) < (i:ℝ))
    (hX : ∀ i ∈ A, (i : ℝ) ≤ scale n (3/13)) :
    p.cost A ≤ 112 * C * shortScale n m c := by
  have hs := fun i hi => p.j2 i (hpos i hi) (hA i hi) (hX i hi)
  apply p.jcharge (a := 1/2) (b := 2) hC hn hm hpos _ (by norm_num) (by norm_num)
    (fun i hi => (hs i hi).2)
  · exact t.sum_j2 hn hpos (fun i hi => (hA i hi).le) hX (fun i hi => (hs i hi).1)
  · intro i hi
    rw [← scale_sqrt]
    exact (hX i hi).trans (scale_mono hn (by norm_num))

theorem sum_j3 (hC : 0 ≤ C) (hn : 0 < n) (hm : n ≤ 4*m)
    (hpos : ∀ i ∈ A, 0 < i) (hA : ∀ i ∈ A, scale n (3/13) < (i:ℝ))
    (hX : ∀ i ∈ A, (i : ℝ) ≤ scale n cutoff) :
    p.cost A ≤ 112 * C * shortScale n m c := by
  have hs := fun i hi => p.j3 i (hpos i hi) (hA i hi) (hX i hi)
  apply p.jcharge (a := 2/5) (b := 5/2) hC hn hm hpos _ (by norm_num) (by norm_num)
    (fun i hi => (hs i hi).2)
  · exact t.sum_j3 hn hpos (fun i hi => (hA i hi).le) hX (fun i hi => (hs i hi).1)
  · intro i hi
    rw [← scale_sqrt]
    exact (hX i hi).trans (scale_mono hn (by norm_num [cutoff]))

theorem sum_near (hC : 0 ≤ C) (hn : 0 < n) (hm : n ≤ 4*m)
    {Q : ℝ} (hQ : 0 ≤ Q) (hq : NearCoefficient c Q)
    (hpos : ∀ i ∈ A, 0 < i) (hA : ∀ i ∈ A, scale n cutoff < (i:ℝ))
    (hX : ∀ i ∈ A, (i : ℝ) ≤ Real.sqrt n) :
    p.cost A ≤ 7 * C * Q * moment (c+1) * core n m := by
  have hs := fun i hi => p.near i (hpos i hi) (hA i hi) (hX i hi)
  have hw := W_nonneg n
  calc
    _ ≤ C * (Q * ((m:ℝ) * W n)) * (7 * Real.sqrt n * moment (c+1)) := by
      apply p.weighted (V := qUnit n m c) (F := fun i => ((band n i:ℝ)+1)^c)
        hC (by positivity) (fun i hi => (hs i hi).2)
      · exact fun i hi => hq hn hm (hA i hi).le (hX i hi)
      · exact t.sum_near c hn hpos hX (fun i hi => (hs i hi).1)
    _ = _ := by unfold core; ring

theorem sum_single (hC : 0 ≤ C) (hn : 0 < n) (hm : n ≤ 4*m)
    (hpos : ∀ i ∈ A, 0 < i) (hX : ∀ i ∈ A, Real.sqrt n < (i:ℝ)) :
    p.cost A ≤ 13 * C * core n m := by
  unfold cost
  calc
    _ ≤ ∑ i ∈ A, C * ((t.wins i:ℝ) * search n m i) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_assoc]
      exact p.single i (hpos i hi) (hX i hi)
    _ = C * ∑ i ∈ A, (t.wins i:ℝ) * search n m i := (mul_sum _ _ _).symm
    _ ≤ C * (13 * core n m) :=
      mul_le_mul_of_nonneg_left (t.sum_long hn hm hpos (fun i hi => (hX i hi).le)) hC
    _ = _ := by ring

end Contracts

end

end GMP.Time
