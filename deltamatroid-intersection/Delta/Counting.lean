module

public import Delta.Choice

/-! Finite counting, including collisions of a one-coordinate overwrite. -/
@[expose] public section

namespace Delta
open Finset Function
noncomputable section
open scoped Classical

variable {X Y E Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]

def count (p : X → Prop) := (univ.filter p).card

theorem count_eq (p : X → Prop) [d : DecidablePred p] :
    count p = (univ.filter p).card := by
  unfold count; congr 2

theorem count_sum (p : X → Prop) : count p = ∑ x, if p x then 1 else 0 := by
  simp [count]

theorem count_all {p : X → Prop} (h : ∀ x, p x) : count p = Fintype.card X := by
  simp [count, h]

theorem count_mono {p q : X → Prop} (h : ∀ x, p x → q x) : count p ≤ count q :=
  card_le_card (monotone_filter_right _ (fun x _ => h x))

theorem count_compl (p : X → Prop) :
    count p + count (fun x => ¬ p x) = Fintype.card X := by
  rw [count_eq, count_eq (fun x => ¬p x)]
  exact (card_filter_add_card_filter_not (s := univ) p).trans card_univ

theorem count_congr {p : X → Prop} {q : Y → Prop} (e : X ≃ Y) (h : ∀ x, p x ↔ q (e x)) :
    count p = count q := by
  rw [count_sum, count_sum]
  exact Fintype.sum_equiv e _ _ fun i => if_congr (h i) rfl rfl

theorem count_pi (p : X → Prop) (Y : Type*) [Fintype Y] :
    count (fun x : Y → X => ∀ i, p (x i)) = (count p) ^ Fintype.card Y := by
  let e : {x : Y → X // ∀ i, p (x i)} ≃ (Y → {x // p x}) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold count
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype]

theorem count_almost {p : X → Prop} (h : ∀ i j, ¬p i → ¬p j → i = j) :
    Fintype.card X - 1 ≤ count p := by
  have ht := count_compl p
  have hle : count (fun x => ¬p x) ≤ 1 := by
    rw [count_eq]
    apply card_le_one.mpr
    exact fun i hi j hj => h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  omega

variable [DecidableEq E] [Fintype E]

theorem count_release (e : E) (p q : (E → Ω) → Prop)
    (h : ∀ x, p x → ∀ u v, ¬q (update x e u) → ¬q (update x e v) → u = v) :
    (Fintype.card Ω - 1) * count p ≤ Fintype.card Ω * count q := by
  let φ := fun z : (E → Ω) × Ω => (update z.1 e z.2, z.1 e)
  have hinv : Involutive φ := by
    rintro ⟨x,y⟩; simp [φ]
  have he : ∑ x : E → Ω, count (fun u => q (update x e u)) = Fintype.card Ω * count q := by
    have eq := Fintype.sum_bijective φ hinv.bijective
      (fun z => if q (update z.1 e z.2) then (1 : ℕ) else 0)
      (fun z => if q z.1 then (1 : ℕ) else 0) (by intros; rfl)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
    simp only [count_sum, Finset.mul_sum]
    refine eq.trans (sum_congr rfl fun x _ => ?_)
    change ∑ _ : Ω, (if q x then 1 else 0 : ℕ) = _
    rw [sum_const, card_univ, smul_eq_mul]
  rw [← he, count_sum, Finset.mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : p x
  · simpa [hx] using (count_almost (p := fun y => q (update x e y)) (h x hx))
  · simp [hx]

theorem count_iterate (B : Finset E) (p : Finset E → (E → Ω) → Prop)
    (hQ : 0 < Fintype.card Ω) (hi : ∀ x, p ∅ x)
    (h : ∀ S ⊆ B, ∀ e ∈ B, e ∉ S → ∀ x, p S x →
      ∀ u v, ¬p (insert e S) (update x e u) → ¬p (insert e S) (update x e v) → u = v) :
    Fintype.card Ω ^ (Fintype.card E - B.card) * (Fintype.card Ω - 1)^B.card ≤ count (p B) := by
  induction B using Finset.induction_on with
  | empty => simp [count_all hi]
  | @insert e S he ih =>
    specialize ih fun T ht i hi' => h T (ht.trans (subset_insert _ _)) i (mem_insert_of_mem hi')
    have step := count_release e (p S) (p (insert e S))
      (h S (subset_insert _ _) e (mem_insert_self _ _) he)
    apply Nat.le_of_mul_le_mul_left _ hQ
    rw [card_insert_of_notMem he]
    have hlt := card_le_univ (insert e S)
    rw [card_insert_of_notMem he] at hlt
    have hpow : Fintype.card E - S.card = Fintype.card E - (S.card + 1) + 1 := by omega
    refine le_trans ?_ ((Nat.mul_le_mul_left _ ih).trans step)
    rw [hpow, pow_succ, pow_succ]
    exact le_of_eq (by ring)

/-- Bernoulli's inequality in the integer form needed for uniform sampling. -/
theorem bernoulli_nat (Q k : ℕ) (hQ : 0 < Q) :
    Q * Q^k ≤ Q * (Q-1)^k + k * Q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : (Q-1)^k ≤ Q^k := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    calc
      _ ≤ Q * (Q * (Q-1)^k + k * Q^k) := by
        rw [pow_succ, mul_comm (Q^k)]
        exact Nat.mul_le_mul_left _ ih
      _ = Q * ((Q-1)^k * (Q-1) + (Q-1)^k) + k * (Q^k*Q) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hQ]; ring
      _ ≤ _ := by
        rw [pow_succ, pow_succ]
        exact (Nat.add_le_add_right (Nat.mul_le_mul_left Q
          (Nat.add_le_add_left hle _)) _).trans (le_of_eq (by ring))

theorem count_failure {p : X → Prop} {Q k d : ℕ} (hQ : 0 < Q)
    (hcard : Fintype.card X = Q^(k+d))
    (h : Q^k * (Q-1)^d ≤ count p) :
    Q * count (fun x => ¬ p x) ≤ d * Fintype.card X := by
  have hg : Q * Fintype.card X ≤ Q * count p + d * Fintype.card X := by
    rw [hcard, pow_add]
    calc
      _ = Q^k * (Q * Q^d) := by ring
      _ ≤ Q^k * (Q * (Q-1)^d + d * Q^d) := Nat.mul_le_mul_left _ (bernoulli_nat _ _ hQ)
      _ = Q * (Q^k * (Q-1)^d) + d * (Q^k*Q^d) := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  have he := congrArg (Q * ·) (count_compl p)
  rw [mul_add] at he
  omega

end
end Delta
