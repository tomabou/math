import NR15.Tier.Separation

/-!
Link each label to its nearest predecessor. At any positive scale
only a packing can require that scale. This gives a lightly weighted
tree without a minimum-spanning-tree program.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence
open Finset
variable {I : Type} [DecidableEq I] {n : ℕ} {K : Finset I}
  {S : Set (Finset I)} {E : Wires I}
  {s : Fin n → Finset I} {d : Fin n → ℕ}

structure Short (K : Finset I) (s : Fin n → Finset I) (d : Fin n → ℕ) : Prop where
  bound : ∀ i, d i ≤ K.card
  prior : ∀ i j, j < i → d i ≤ distance K (s i) (s j)

def far (d : Fin n → ℕ) (t : ℕ) := univ.filter (fun i => t ≤ d i)

theorem Short.separate (h : Short K s d) (t : ℕ) {i j : Fin n}
    (hi : i ∈ far d t) (hj : j ∈ far d t) (e : i ≠ j) : t ≤ distance K (s i) (s j) := by
  rcases lt_or_gt_of_ne e with u|u
  · rw [distance_symm]
    exact le_trans (mem_filter.mp hj).2 (h.prior _ _ u)
  · exact le_trans (mem_filter.mp hi).2 (h.prior _ _ u)

theorem Short.pack (h : Short K s d) (q : Connects E S)
    (inc : ∀ i, s i ∈ S) {t : ℕ} (pos : 0 < t) :
    (far d t).card * t ≤ 4 * length K E + K.card := by
  by_cases more : 1 < (far d t).card
  · have inj : Set.InjOn s (far d t) := by
      intro i hi j hj e
      by_contra n
      have y := h.separate _ hi hj n
      rw [e,distance_self] at y
      omega
    have use : ∀ x ∈ (far d t).image s, x ∈ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact inc _
    have sep : Separated K ((far d t).image s) t := by
      intro x hx y hy n
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact h.separate _ hi hj (fun e => n (congrArg s e))
    rw [← card_image_of_injOn inj] at more ⊢
    exact (packing q use sep more).trans (Nat.le_add_right _ _)
  by_cases v : (far d t).card = 0
  · simp [v]
  obtain ⟨i,g⟩ := card_pos.mp (Nat.pos_of_ne_zero v)
  have eq : (far d t).card = 1 := by omega
  rw [eq,one_mul]
  exact ((mem_filter.mp g).2.trans (h.bound i)).trans (Nat.le_add_left _ _)

theorem Short.total (h : Short K s d) (q : Connects E S) (inc : ∀ i, s i ∈ S) :
    ∑ i, d i ≤ (Nat.log 2 K.card + 1) * (2 * (4*length K E + K.card)) := by
  let D := Nat.log 2 K.card + 1
  let a (i : Fin n) (k : ℕ) := if 2^k ≤ d i then 2^k*2 else 0
  have first (i : Fin n) : d i ≤ ∑ k ∈ range D, a i k := by
    by_cases e : d i = 0
    · simp [e]
    have m : Nat.log 2 (d i) ∈ range D :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (h.bound i)))
    refine le_trans ?_ (single_le_sum (f := a i) (fun _ _ => Nat.zero_le _) m)
    unfold a
    rw [ite_eq_left (Nat.pow_log_le_self 2 e),← pow_succ]
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
  have bound (k : ℕ) : ∑ i, a i k ≤ 2 * (4 * length K E + K.card) := by
    have eq : ∑ i, a i k = (far d (2^k)).card * (2^k*2) := by
      unfold a far
      rw [← sum_filter,sum_const,smul_eq_mul]
    rw [eq,← mul_assoc,mul_comm]
    exact Nat.mul_le_mul_left _ (h.pack q inc (pow_pos (by decide) _))
  have w := sum_le_sum (s := univ) (fun i _ => first i)
  rw [sum_comm] at w
  apply w.trans
  simpa [D] using sum_le_sum (s := range D) (fun k _ => bound k)

end NR15.Tier.Incidence
