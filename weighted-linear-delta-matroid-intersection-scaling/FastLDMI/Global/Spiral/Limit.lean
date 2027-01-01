import FastLDMI.Global.Spiral.Index

/-! # The logarithmic factors fit uniformly inside the return allowance -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}


def room : ℝ := 1/32

theorem small_power (N : ℕ) : ((N:ℝ)^room)^32 = (N:ℝ) := by
  rw [← Real.rpow_mul_natCast (by positivity),show room*(32:ℕ)=(1:ℝ) by unfold room;norm_num,
    Real.rpow_one]

theorem after {C : ℝ} (w : 0 < C) (t : ⌈C^32⌉₊ < N) :
    C*(N:ℝ)^room ≤ (Finder.Plate.slack N:ℝ) := by
  have g := (Nat.le_ceil (C^32)).trans (Nat.cast_le (α:=ℝ) |>.mpr t.le)
  have h : C ≤ (N:ℝ)^room := by
    apply (pow_le_pow_iff_left₀ w.le (by positivity) (by decide : 32 ≠ 0)).mp
    rwa [small_power]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16 ≠ 0)).mp
  rw [← pow_two,← pow_mul,show 2*16=32 by decide,small_power]
  exact_mod_cast slack_cover N

theorem larger (w : Profile u n r a c) (t : n ≤ N) : Profile u N r a c := by
  have k := w.positive
  refine ⟨k,w.nonneg,w.le.trans ?_⟩
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr t) w.nonneg) k.le
  · exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (bits_mono t)) _

theorem enough {g : ℕ → ℕ} (w : Series g c) (gap : 2*c < room)
    (L : ℕ) (l : 0 < L) :
    ∃ T : ℕ, ∀ {N n : ℕ}, 0 < n → n ≤ N → T < N →
      L*(pitch N*g n)^2*(bits N)^3 ≤ Finder.Plate.slack N := by
  obtain ⟨r,a,s⟩ := w
  obtain ⟨k,d,z⟩ := pitch_profile
  let F := prefactor (k+r) (d*a) c room
  refine ⟨⌈((L:ℝ)*F)^32⌉₊,?_⟩
  intro N n p t j
  have b := p.trans_le t
  have h := (z N b).times (larger (s n p) t) b
  rw [zero_add] at h
  have e := absorb h b gap
  have pos : 0 < F := prefactor_pos _ h.positive gap
  suffices (L:ℝ)*((pitch N:ℝ)*(g n:ℝ))^2 * (bits N:ℝ)^3 ≤
      (Finder.Plate.slack N:ℝ) by exact_mod_cast this
  rw [mul_assoc]
  rw [Nat.cast_mul] at e
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg L)).trans
    ((mul_assoc (L:ℝ) F _).symm.le.trans (after (by positivity) j))

end
end FastLDMI.Global.Spiral
