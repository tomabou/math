import FastLDMI.ScalingPass

/-! # Scalar ranges of digits and prices -/

namespace FastLDMI.Scaling.Driver
open Task
noncomputable section
namespace Shield
variable {X S : Type} {n W m k t : Nat} {P : Routines X S m}
  {c : Fin m → Int} {x : X} {u v : Stage X S m}

/-- A polynomial bound on the place and both fields of every digit. -/
def width (n W : Nat) := 2^15 * n^3 * (W+1)

theorem split_width (hn : 0 < n) :
    2 * peak n W ≤ width n W ∧ 1026 * n ≤ width n W := by
  have u : n ≤ n^3*(W+1) :=
    Nat.le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos W))
  have a := peak_small (W:=W) hn
  unfold width
  rw [Nat.mul_assoc] at a ⊢
  omega

theorem power_width (hn : 0 < n) (s : k ≤ horizon n W) :
    (power k).natAbs ≤ width n W := by
  have v := split_width (W:=W) hn
  have a := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) s
  change 2^k ≤ width n W
  apply Nat.le_trans a
  by_cases r : peak n W = 0
  · simp only [horizon,bits,r,Nat.log2_zero]
    omega
  unfold horizon bits
  rw [Nat.pow_succ]
  have b : 2^(peak n W).log2 ≤ peak n W := (Nat.le_log2 r).mp (Nat.le_refl _)
  omega

structure Bounded (n W : Nat) (p : Pending X m) : Prop where
  positive : 0 < p.2.1
  place : p.2.1.natAbs ≤ width n W
  mark : p.1.2.natAbs ≤ width n W
  digit : ∀ i, (p.2.2 i).1.natAbs ≤ width n W
  residue : ∀ i, 0 ≤ (p.2.2 i).2 ∧ (p.2.2 i).2 < p.2.1
  argument : ∀ i, ((Driver.argument p).2.2 i).natAbs ≤ 8*width n W

/-- Each pair of integers is a quotient and remainder of a single input
slot. The place and amplification are common to all slots. -/
def Holds (n W : Nat) (c : Fin m → Int) (p : Pending X m) : Prop :=
  ∃ k ≤ horizon n W, p.1.2 = reset n ∧ p.2.1 = power k ∧
    ∀ i, Represents (amplified n c i) (power k) (p.2.2 i)

theorem Holds.bounded {p : Pending X m} (h : Holds n W c p)
    (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Bounded n W p := by
  obtain ⟨k,hk,l,e,r⟩ := h
  obtain ⟨a,b⟩ := split_width (W:=W) hn
  have f : p.1.2.natAbs ≤ width n W := by
    rw [l,reset,Int.natAbs_natCast]
    have := bits_le hn
    unfold base quota
    omega
  have d (i : Fin m) : (p.2.2 i).1.natAbs ≤ width n W := by
    apply Nat.le_trans (Nat.le_trans (r i).sizes.1 (amplified_bound (hc i)))
    omega
  refine ⟨e ▸ power_pos k,?_,f,d,?_,?_⟩
  · rw [e];exact power_width hn hk
  · intro i
    rw [e]
    exact ⟨(r i).1,(r i).2.1⟩
  intro i
  have := d i
  simp only [Driver.argument,price]
  omega

end Shield

end
end FastLDMI.Scaling.Driver
