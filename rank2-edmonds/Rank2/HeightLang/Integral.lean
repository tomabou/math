import Rank2.Synth.Weight
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Bounded integral expressions give the additive and multiplicative
height rules. Sums are formed by balanced binary addition. -/
set_option autoImplicit false
namespace Rank2.Synth.Integral
variable {K : Type} [Field K] {x : ℕ → K} {b c : ℕ} {y z : K}

theorem mono (hy : Integral x b y) (h : b ≤ c) : Integral x c y := by
  obtain ⟨t,ht,hw,he⟩ := hy
  exact ⟨t,ht,hw.trans h,he⟩

theorem zero (x : ℕ → K) : Integral x 0 0 := ⟨.zero,rfl,le_rfl,rfl⟩
theorem one (x : ℕ → K) : Integral x 0 1 := ⟨.one,rfl,le_rfl,rfl⟩
theorem var (x : ℕ → K) (i : ℕ) : Integral x 1 (x i) := ⟨.var i,rfl,le_rfl,rfl⟩

theorem neg (hy : Integral x b y) : Integral x b (-y) := by
  obtain ⟨t,ht,hw,rfl⟩ := hy
  exact ⟨.neg t,ht,hw,rfl⟩

theorem mul (hy : Integral x b y) (hz : Integral x c z) : Integral x (b+c) (y*z) := by
  obtain ⟨t,ht,hw,rfl⟩ := hy
  obtain ⟨s,hs,hv,rfl⟩ := hz
  exact ⟨.mul t s,by simp [Tm.light,ht,hs],Nat.add_le_add hw hv,rfl⟩

theorem add (hy : Integral x b y) (hz : Integral x b z) : Integral x (b+1) (y+z) := by
  obtain ⟨t,ht,hw,rfl⟩ := hy
  obtain ⟨s,hs,hv,rfl⟩ := hz
  exact ⟨.add t s,by simp [Tm.light,ht,hs],Nat.succ_le_succ (max_le hw hv),rfl⟩

open Finset

theorem sum {I : Type} {s : Finset I} {u : I → K} (hu : ∀ i, Integral x b (u i))
    (hc : s.card ≤ 2^c) : Integral x (b+c) (∑ i ∈ s, u i) := by
  classical
  induction c generalizing s with
  | zero =>
    rw [pow_zero] at hc
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      exact (zero x).mono (Nat.zero_le _)
    obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr h))
    rw [sum_singleton]
    exact hu _
  | succ c ih =>
    rw [pow_succ,Nat.mul_two] at hc
    by_cases he : s.card ≤ 2^c
    · exact (ih he).mono (by omega)
    obtain ⟨a,ha,he⟩ := exists_subset_card_eq (le_of_not_ge he)
    have ht : (s \ a).card ≤ 2^c := by
      rw [card_sdiff_of_subset ha,he]
      omega
    rw [← sum_sdiff ha,← Nat.add_assoc]
    exact (ih ht).add (ih he.le)

end Rank2.Synth.Integral
