module

public import Delta.Exponent

/-! Probability on the sample space of independent fair bits. -/
@[expose] public section

namespace Delta
noncomputable section

variable {n t u : ℕ} {c : ℝ}

def repeats (n : ℕ) (c : ℝ) : ℕ := ⌈c⌉₊ * width n

theorem confidence_power (n : ℕ) (c : ℝ) :
    ((n:ℝ)+1)^c ≤ (2:ℝ)^repeats n c := by
  have hn : (n:ℝ)+1 ≤ 2^width n := by
    have he : n+1 ≤ 2^width n := by
      by_cases hp : 0 < n
      · have := (width_bounds hp).1; omega
      · have := Nat.pow_pos (n := width n) (by decide : 0 < 2); omega
    exact_mod_cast he
  calc
    _ ≤ ((n:ℝ)+1)^(⌈c⌉₊:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)
    _ = ((n:ℝ)+1)^⌈c⌉₊ := Real.rpow_natCast _ _
    _ ≤ ((2:ℝ)^width n)^⌈c⌉₊ := by gcongr
    _ = _ := by rw [repeats,← pow_mul,Nat.mul_comm]

variable {E : Type} [Fintype E] [DecidableEq E] {F : Type*} [Field F] [DecidableEq F]

def successProbability (M : Machine E t u) (I : Input E F) : ℝ :=
  (count (fun x => I.Success (M.run I x).value) : ℝ) / Fintype.card (Tape E t u)

theorem Exact.probability {M : Machine E t u} {I : Input E F} {z : ℕ}
    (h : Exact M I z) (hu : u = repeats (Fintype.card E) c) :
    1 - ((Fintype.card E:ℝ)+1)^(-c) ≤ successProbability M I := by
  let n := Fintype.card E
  let p := fun x => I.Success (M.run I x).value
  let a : ℝ := count p
  let b : ℝ := count (fails M I)
  let d : ℝ := Fintype.card (Tape E t u)
  have hd : 0 < d := by
    unfold d
    rw [fair_card]
    positivity
  have hn : 0 < (n:ℝ)+1 := by positivity
  have he : a + b = d := by
    unfold a b d
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) (count_compl p)
  have hb : (2:ℝ)^u * b ≤ d := by unfold b d; exact_mod_cast h.2
  have hc : ((n:ℝ)+1)^c ≤ (2:ℝ)^u := by rw [hu]; exact confidence_power _ _
  have hx : ((n:ℝ)+1)^c * b ≤ d :=
    (mul_le_mul_of_nonneg_right hc (by unfold b; positivity)).trans hb
  have hy : b ≤ ((n:ℝ)+1)^(-c)*d := by
    rw [Real.rpow_neg hn.le,inv_mul_eq_div,le_div_iff₀' (Real.rpow_pos_of_pos hn _)]
    exact hx
  change 1 - ((n:ℝ)+1)^(-c) ≤ a / d
  rw [le_div_iff₀ hd]
  linarith only [hy,he]

end
end Delta
