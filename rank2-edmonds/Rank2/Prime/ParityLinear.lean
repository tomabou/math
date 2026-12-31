import Rank2.Prime.ParityDirect

/-! Deterministic linear matroid parity over arbitrary fields, with a rational
peak-height polynomial in the total bit length of the given columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Polynomial

variable {n m : ℕ} {K : Type} [Field K] {U : Matrix (Fin n) (Line m) K}
    {s : Support m} {y : Primal.Report n n m} {g : Gauge K} {b w : ℕ}
    {P Q : ℕ[X]} {q : Solver n m} {ε : ℝ}

theorem direct_polynomial (P : ℕ[X]) :
    ∃ Q : ℕ[X], ∀ {n m}, 0 < n → 0 < m → ∀ U : Matrix (Fin n) (Line m) ℚ,
      entries U + 5 + P.eval (inputLength (model U)) ≤ Q.eval (entries U) := by
  let L := fun x : ℕ => x
  have hl : Poly L L := Poly.basic fun _ => le_rfl
  have hb := hl.add (Poly.const _ 5)
  have ha := hl.mul (hl.mul hb)
  have hv := (((Poly.const _ 1).add ha).add ha).add ha
  obtain ⟨Q,hQ⟩ := hb.add (Poly.eval P hv)
  refine ⟨Q,fun {n m} hn hm U => ?_⟩
  have ht := entries_card U
  simp only [Fintype.card_fin,line_size] at ht
  have hi := (Nat.le_mul_of_pos_right n (show 0 < m*2 by omega)).trans ht
  have hj := (Nat.le_mul_of_pos_left _ hn).trans ht
  obtain ⟨hc,hu,hv⟩ := (encode_ok (entries_small U)).2
  have hx := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (Exponent.entries_upper hc) 1)
      (Exponent.entries_upper hu)) (Exponent.entries_upper hv)
  simp only [Fintype.card_fin,line_size] at hx
  refine le_trans ?_ (hQ (entries U))
  apply Nat.add_le_add le_rfl
  apply eval_mono
  exact hx.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul hi (Nat.mul_le_mul_right _ hi)) _)
    (Nat.mul_le_mul hi (Nat.mul_le_mul_right _ hj)))
    (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ hi)))

theorem direct_pairs (hq : Gives q w P)
    (hp : ∀ U : Matrix (Fin n) (Line m) ℚ,
      entries U + 5 + P.eval (inputLength (model U)) ≤ Q.eval (entries U)) :
    GivesPairs (encodeDirect q) (directW n m w) Q := by
  constructor
  · intro K _ _ U
    have hu : Small none 0 U := fun _ _ => le_rfl
    have h := hq.1 K (model U)
    have he := direct_ok (q := q) hu h.1 h.2
    exact ⟨he.1,he.2.1,he.2.2.1⟩
  · intro U
    have h := hq.2 (model U)
    have he := direct_ok (q := q) (entries_small U) h.1 h.2.1
    exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.trans
      ((Nat.add_le_add_left h.2.2 _).trans (hp U))⟩

theorem direct_budget (n m w : ℕ) :
    directW n m w ≤ w + 60*(extent n n m * extent n n m) := by
  unfold directW encodeW extent
  nlinarith [Nat.zero_le (m*m),Nat.zero_le (n*n),Nat.zero_le (n*m)]

def LinearSpeed (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ n m : ℕ,
    ∃ (q : Routine n m) (w : ℕ), GivesPairs q w P ∧
      (w:ℝ) ≤ D*((extent n n m:ℝ)^(9/4+ε) + (width m:ℝ)^(599/200+ε))

theorem linear_speed (hε : 0 < ε) : LinearSpeed ε := by
  obtain ⟨D,P,hD,h⟩ := speed hε
  obtain ⟨Q,hQ⟩ := direct_polynomial P
  refine ⟨D+60,Q,by positivity,fun n m => ?_⟩
  obtain ⟨q,w,hq,hw⟩ := h n m
  have ht : ∃ f : Routine n m, GivesPairs f (directW n m w) Q := by
    by_cases he : n = 0 ∨ m = 0
    · exact ⟨_,blank_pairs he Q w⟩
    · exact ⟨_,direct_pairs hq (hQ (by omega) (by omega))⟩
  obtain ⟨f,hf⟩ := ht
  refine ⟨f,_,hf,le_trans (Nat.cast_le.mpr (direct_budget ..)) ?_⟩
  rw [add_mul]
  push_cast
  exact add_le_add hw (mul_le_mul_of_nonneg_left
    ((Elim.square_le (by unfold extent;omega) (by linarith)).trans
      (le_add_of_nonneg_right (by positivity))) (by norm_num))

end Rank2.Parity

