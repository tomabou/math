import Mathlib.Algebra.BigOperators.Field
import WeightedEdmonds.Algorithm.Schedule
import WeightedEdmonds.Model.Field

/-
Balanced height bounds on finite sums of integral numerators, product
bounds, and a common denominator for a finite input family. The
number of summands may be exponential; only its logarithm is charged
to this analytical bound.
-/

noncomputable section
namespace Cost
open scoped Classical

variable {K k ι : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {B : ℕ}

theorem Whole.sum (s : Finset ι) (f : ι → k) (hf : ∀ i ∈ s, Whole H (f i)) :
    Whole H (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact whole_zero (H := H) (k := k)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem Whole.prod (s : Finset ι) (f : ι → k) (hf : ∀ i ∈ s, Whole H (f i)) :
    Whole H (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact whole_one (H := H) (k := k)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem Whole.hgt_sum_of_card (s : Finset ι) (f : ι → k)
    (hf : ∀ i ∈ s, Whole H (f i)) (hb : ∀ i ∈ s, hgt H (f i) ≤ B)
    {n : ℕ} (hc : s.card ≤ 2^n) :
    hgt H (∑ i ∈ s, f i) ≤ B + 2 + n := by
  induction n generalizing s with
  | zero =>
    by_cases he : s.card = 0
    · rw [Finset.card_eq_zero.mp he,Finset.sum_empty]
      exact (hgt_zero (H := H) (k := k)).trans (by omega)
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by simp at hc; omega)
    rw [Finset.sum_singleton]
    exact (hb i (Finset.mem_singleton_self i)).trans (by omega)
  | succ n ih =>
    rw [pow_succ] at hc
    obtain ⟨t,ht,he⟩ := Finset.exists_subset_card_eq (min_le_left s.card (2^n))
    have hv : s \ t ⊆ s := Finset.sdiff_subset
    have hl := Whole.sum (s \ t) f (fun i hi => hf i (hv hi))
    have hr := Whole.sum t f (fun i hi => hf i (ht hi))
    rw [← Finset.sum_sdiff ht]
    apply (hl.hgt_add hr).trans
    apply Nat.succ_le_succ
    exact max_le
      (ih _ (fun i hi => hf i (hv hi)) (fun i hi => hb i (hv hi))
        (by rw [Finset.card_sdiff_of_subset ht]; omega))
      (ih _ (fun i hi => hf i (ht hi)) (fun i hi => hb i (ht hi)) (by omega))

variable (H) in
theorem hgt_prod (s : Finset ι) (f : ι → k) :
    hgt H (∏ i ∈ s, f i) ≤ 2 + ∑ i ∈ s, hgt H (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,Nat.add_zero]; exact hgt_one (H := H) (k := k)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (hgt_mul H _ _).trans (by omega)

variable (H) in
theorem hgt_prod_le (s : Finset ι) (f : ι → k)
    (hf : ∀ i ∈ s, hgt H (f i) ≤ B) :
    hgt H (∏ i ∈ s, f i) ≤ 2 + s.card*B := by
  apply (hgt_prod H s f).trans
  apply Nat.add_le_add_left
  simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul (fun i => hgt H (f i)) B hf

variable (H) in
theorem hgt_clear [Fintype ι] (f : ι → k) (hf : ∀ i, hgt H (f i) ≤ B) :
    ∃ z : k, Whole H z ∧ z ≠ 0 ∧ hgt H z ≤ 2 + Fintype.card ι*B ∧
      ∀ i, Whole H (z*f i) ∧ hgt H (z*f i) ≤ 2 + Fintype.card ι*B := by
  choose u v hu hv hn hq h₁ h₂ using (fun i => hgt_fraction H (f i))
  let s : Finset ι := Finset.univ
  have he : s.card = Fintype.card ι := Finset.card_univ
  have hb (i : ι) : hgt H (v i) ≤ B := (h₂ i).trans (hf i)
  refine ⟨∏ i ∈ s, v i,Whole.prod _ _ (fun i _ => hv i),
    Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),?_,?_⟩
  · rw [← he]
    exact hgt_prod_le H _ _ (fun i _ => hb i)
  · intro i
    have hi : i ∈ s := Finset.mem_univ i
    have hx : (∏ j ∈ s, v j) * f i = (∏ j ∈ s.erase i, v j) * u i := by
      rw [← s.prod_erase_mul v hi,mul_assoc,hq i,mul_div_cancel₀ _ (hn i)]
    rw [hx]
    refine ⟨(Whole.prod _ _ (fun i _ => hv i)).mul (hu i),?_⟩
    apply (hgt_mul H _ _).trans
    have hr := hgt_prod_le H (s.erase i) v (fun i _ => hb i)
    rw [← he,← Finset.card_erase_add_one hi,Nat.succ_mul]
    exact (Nat.add_le_add hr ((h₁ i).trans (hf i))).trans (by omega)

end Cost

end

/-
An expansion of a single shifted degree slice in all characteristics.
The sign and both families of scalar factors have finite index sets
of polynomial logarithmic cardinality.
-/

noncomputable section
namespace RCost.Expansion
open MvPolynomial WScaling WScaling.Polynomial

variable {n m : ℕ} {k : Type} [Field k] (D : Square m k) (A : Fin n → Square m k)

def select : Option (Fin n) → Square m k
  | none => D
  | some i => A i

def entryAt (σ : Equiv.Perm (Fin m)) (q : Choice n m) (i : Fin m) :=
  select D A (q i) (σ i) i

theorem decompose (i j : Fin m) :
    pencil D A i j =
      ∑ a : Option (Fin n), C (select D A a i j) * atom k a := by
  rw [Fintype.sum_option]
  simp [pencil,entry,select,atom_none,atom_some,mul_comm]

theorem diagonal (σ : Equiv.Perm (Fin m)) :
    ∏ i, pencil D A (σ i) i =
      ∑ q : Choice n m, C (∏ i, entryAt D A σ q i) * monomial (power q) 1 := by
  simp_rw [decompose]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact atom_factor (entryAt D A σ q) q

def sign (k : Type) [Field k] (σ : Equiv.Perm (Fin m)) : k :=
  ((Equiv.Perm.sign σ : ℤ) : k)

theorem determinant :
    (pencil D A).det =
      ∑ σ : Equiv.Perm (Fin m), C (sign k σ) *
        ∑ q : Choice n m, C (∏ i, entryAt D A σ q i) * monomial (power q) 1 := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [diagonal,sign,map_intCast]

theorem lane_det (p : Weight n) (μ j : ℤ) (θ : Fin n → k) (β : Mon n) :
    lane p μ j θ β (pencil D A).det =
      ∑ σ : Equiv.Perm (Fin m), sign k σ *
        ∑ q : Choice n m, (∏ i, entryAt D A σ q i) *
          (if dot p (power q) - μ = j then
            ∑ b : Fin m → Bool,
              if power (mask q b) = β then ∏ i, evalPart θ (q i) (b i) else 0
           else 0) := by
  rw [determinant]
  simp only [lane_sum,lane_scalar,lane_monomial,shift_choice_coeff]

end RCost.Expansion

end

/-
Bounded integral numerators. The scalar clearing a denominator
passes through an entire sum, so the logarithmic charge for that
sum is independent of the number of input rational denominators.
-/

noncomputable section
namespace RCost.Expansion
open Cost

structure Limited {K k : Type} [Field K] [Field k] (H : K → ℕ) [Work H k]
    (b : ℕ) (x : k) : Prop where
  whole : Whole H x
  small : hgt H x ≤ b

namespace Limited
variable {K k : Type} [Field K] [Field k] {H : K → ℕ} [Work H k]
    {u v x y : k} {b c n : ℕ}

theorem zero (hb : 2 ≤ b) : Limited H b (0:k) :=
  ⟨whole_zero H k,(hgt_zero H k).trans hb⟩

theorem scaled_zero (u : k) (hb : 2 ≤ b) : Limited H b (u * 0) := by
  rw [mul_zero]
  exact zero hb

theorem mul (h : Limited H b x) (g : Limited H c y) : Limited H (b+c) (x*y) :=
  ⟨h.whole.mul g.whole,(hgt_mul H _ _).trans (Nat.add_le_add h.small g.small)⟩

theorem scaled_mul (h : Limited H b (u*x)) (g : Limited H c (v*y)) :
    Limited H (b+c) ((u*v)*(x*y)) := by
  rw [mul_mul_mul_comm]
  exact h.mul g

theorem scaled_sum {ι : Type} [Fintype ι] (f : ι → k)
    (hc : Fintype.card ι ≤ 2^n) (hf : ∀ i, Limited H b (u*f i)) :
    Limited H (b+2+n) (u*∑ i, f i) := by
  rw [Finset.mul_sum]
  refine ⟨Whole.sum _ _ (fun i _ => (hf i).whole),?_⟩
  exact Whole.hgt_sum_of_card _ _ (fun i _ => (hf i).whole)
    (fun i _ => (hf i).small) (by rw [Finset.card_univ]; exact hc)

theorem prod (f : Fin n → k) (hf : ∀ i, Limited H b (f i)) :
    Limited H (2+n*b) (∏ i, f i) := by
  refine ⟨Whole.prod _ _ (fun i _ => (hf i).whole),?_⟩
  have hu := hgt_prod_le H Finset.univ f (fun i _ => (hf i).small)
  rwa [Finset.card_univ,Fintype.card_fin] at hu

theorem scaled_prod (f : Fin n → k) (hf : ∀ i, Limited H b (u*f i)) :
    Limited H (2+n*b) (u^n * ∏ i, f i) := by
  have he := prod (fun i => u*f i) hf
  rwa [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he

theorem power (n : ℕ) (h : Limited H b x) : Limited H (2+n*b) (x^n) := by
  have he := prod (fun _ : Fin n => x) (fun _ => h)
  rwa [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he

theorem scaled_sign (σ : Equiv.Perm (Fin n)) (h : Limited H b (u*x)) :
    Limited H b (u * (sign k σ * x)) := by
  rw [mul_left_comm,sign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
  · simpa [he] using h
  · have hn : Limited H b (-(u*x)) :=
      ⟨h.whole.neg,(hgt_neg H _).trans h.small⟩
    simpa [he] using hn

end Limited
end RCost.Expansion

end

/-
A single cleared denominator simultaneously bounds each center entry,
every t-slice and every polynomial coordinate of the response. The
sizes of the signed weights and t-exponents do not enter the bound.
-/

noncomputable section
namespace RCost.Expansion
open Cost WScaling WScaling.Polynomial

theorem functions_bound (m : ℕ) (ι : Type) [Fintype ι] {b : ℕ}
    (hb : Fintype.card ι ≤ 2^b) :
    Fintype.card (Fin m → ι) ≤ 2^(b*m) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left hb _

theorem bool_bound (m : ℕ) : Fintype.card (Fin m → Bool) ≤ 2^m := by
  simp

theorem choice_bound (n m : ℕ) : Fintype.card (Choice n m) ≤ 2^((n+1)*m) := by
  apply functions_bound
  rw [Fintype.card_option,Fintype.card_fin]
  exact Nat.lt_two_pow_self.le

theorem perm_bound (m : ℕ) : Fintype.card (Equiv.Perm (Fin m)) ≤ 2^(m*m) := by
  have hi : Function.Injective (fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m)) :=
    fun _ _ he => Equiv.ext (congrFun he)
  exact (Fintype.card_le_of_injective _ hi).trans
    (functions_bound m (Fin m) (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le))

variable {K k : Type} [Field K] [Field k] {H : K → ℕ} [Work H k]
    {n m B : ℕ} {z : k} {D : Square m k} {A : Fin n → Square m k} {θ : Fin n → k}

structure Cleared (H : K → ℕ) [Work H k] (B : ℕ) (z : k) (D : Square m k)
    (A : Fin n → Square m k) (θ : Fin n → k) : Prop where
  margin : 2 ≤ B
  common : Limited H B z
  entry : ∀ e i j, Limited H B (z*select D A e i j)
  center : ∀ i, Limited H B (z*θ i)

theorem Cleared.part (h : Cleared H B z D A θ) (e : Option (Fin n)) (b : Bool) :
    Limited H B (z * evalPart θ e b) := by
  cases b with
  | true =>
    simpa [evalPart] using h.common
  | false =>
    cases e with
    | none => exact Limited.scaled_zero _ h.margin
    | some i => exact h.center _

def numBound (n m B : ℕ) :=
  ((2+m*B) + (2+m*B+2+m) + 2 + (n+1)*m) + 2 + m*m

theorem numerator (h : Cleared H B z D A θ) (p : Weight n) (μ j : ℤ) (β : Mon n) :
    Limited H (numBound n m B) ((z^m*z^m) * lane p μ j θ β (pencil D A).det) := by
  rw [lane_det]
  apply Limited.scaled_sum _ (perm_bound m)
  intro σ
  apply Limited.scaled_sign
  apply Limited.scaled_sum _ (choice_bound n m)
  intro q
  apply Limited.scaled_mul
  · exact Limited.scaled_prod _ (fun i => h.entry _ _ _)
  · split
    · apply Limited.scaled_sum _ (bool_bound m)
      intro b
      split
      · exact Limited.scaled_prod _ (fun i => h.part _ _)
      · exact Limited.scaled_zero _ (by omega)
    · exact Limited.scaled_zero _ (by omega)

end RCost.Expansion

end
