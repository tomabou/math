import NR15.SweepScan.Center

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

open Nested.Seats
def cross (n m : ℕ) (f : Mem ℕ) := ∑ i ∈ range m, outside f n (f i)

theorem half (f : Mem ℕ) (p : i < n) (u : i ≠ center n f) :
    n ≤ 2*outside f n i := by
  have q : freq f n (center n f) ≤ outside f n i := by
    apply card_le_card
    intro t w
    exact mem_filter.mpr ⟨(mem_filter.mp w).1,fun e => u (e.symm.trans (mem_filter.mp w).2)⟩
  have v := bigger f p
  have t := opposite f n i
  omega

theorem left (f : Mem ℕ) (p : ∀ i < m, f i < n) :
    n * outside f m (center n f) ≤ 2*cross n m f := by
  unfold cross
  rw [mul_sum]
  have e : n * outside f m (center n f) =
      ∑ i ∈ range m, (if f i ≠ center n f then n else 0) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  rw [e]
  apply sum_le_sum
  intro i h
  split
  · exact half _ (p i (mem_range.mp h)) (by assumption)
  exact Nat.zero_le _

theorem right (f : Mem ℕ) (p : ∀ i < m, f i < n) :
    m * outside f n (center n f) ≤ cross n m f := by
  have e : m * outside f n (center n f) = ∑ _i ∈ range m, outside f n (center n f) := by simp
  rw [e]
  apply sum_le_sum
  intro i h
  have v := bigger f (p i (mem_range.mp h))
  have u := opposite f n (f i)
  have w := opposite f n (center n f)
  omega


end NR15.Rake
