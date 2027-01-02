import NR15.Flag.PriceCount

/-! An observed retirement label is propagated down the local
price path. The price credit is at most seven at either end.
A stage with a marked side branch costs at most eight units
including replenishment of the credit. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Price
open Finset
open scoped Classical

variable {n : ℕ} {used : ℕ → ℕ} {hit : ℕ → Prop}

structure Path (n : ℕ) (used : ℕ → ℕ) (hit : ℕ → Prop) where
  X : ℕ → Type
  target : ℤ
  pivot : ℕ → ℤ
  price : ∀ i, X i → ℤ
  start : X n
  next : ∀ i < n, ∀ x : X (i+1),
    ∃ (y : X i) (t : ℤ), Bound target (pivot i) (price i y) (pivot (i+1))
      (price (i+1) x) t (used i) (hit i)

variable (p : Path n used hit)
include p

theorem Path.interior (j : ℕ) (k : j ≤ n) (x : p.X j) :
    credit p.target (p.pivot j) (p.price j x) + ∑ i ∈ range j, (if hit i then 1 else 0) ≤
      7 + 8 * ∑ i ∈ range j, used i := by
  induction j with
  | zero => simpa using cap p.target (p.pivot 0) (p.price 0 x)
  | succ j ih =>
    obtain ⟨y,t,a⟩ := p.next j k x
    have b := a.next
    have u := ih (Nat.le_of_succ_le k) y
    rw [sum_range_succ,sum_range_succ]
    omega

theorem Path.overlap :
    #((range n).filter hit) ≤ 7 + 8 * ∑ i ∈ range n, used i := by
  have a := p.interior n le_rfl p.start
  simp only [sum_boole,Nat.cast_id] at a
  exact le_of_add_le_right a

end NR15.Flag.Price

