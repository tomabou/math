import SEDC.Encoding
import Mathlib.Data.ZMod.Basic
import WeightedEdmonds.Model.FieldBounds

/-!
# Heights for translated weight slices

The coefficient box is used only in this proof of a height estimate. A
common denominator clears the center. Each monomial has at most `n*d`
slots, and the integral numerator expands into at most
`(d+1)^n * 2^(n*d)` products. The balanced sum estimate charges only
the logarithm of this cardinality. Neither the weights nor the selected
slice appear in the resulting bound.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Compute

open MvPolynomial WScaling WScaling.Polynomial
open RCost.Expansion

variable {n d : ℕ} {k : Type} [Field k]

/-- Coefficients from the prime field of characteristic two. -/
def Binary (g : Poly n k) : Prop :=
  ∀ β, coeff β g = 0 ∨ coeff β g = 1

theorem binary_F (n : ℕ) (k : Type) [Field k] [CharP k 2] :
    Binary (SEDC.F n k) := by
  let φ := ZMod.castHom (dvd_refl 2) k
  rw [← map_F n φ]
  intro β
  rw [coeff_map]
  generalize coeff β (SEDC.F n (ZMod 2)) = a
  have ha : a.val = 0 ∨ a.val = 1 := by have := a.val_lt; omega
  rw [← ZMod.natCast_zmod_val a, map_natCast]
  rcases ha with h|h <;> simp [h]

/-- One slot for each possible repetition of each variable. -/
private def slots (a : WSlope.Exponents (Fin n) d) : Choice n (n*d) :=
  fun u =>
    let ij := finProdFinEquiv.symm u
    if ij.2.val < (a ij.1).val then some ij.1 else none

private theorem count_initial (a : Fin (d+1)) :
    (∑ j : Fin d, if j.val < a.val then 1 else (0 : ℕ)) = a.val := by
  have hf : (Finset.range d).filter (fun j => j < a.val) = Finset.range a.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have := a.isLt
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < a.val then 1 else (0 : ℕ)),
    Finset.sum_boole, hf, Finset.card_range, Nat.cast_id]

/-- Slot labels recover the original monomial, including when either
dimension is zero. -/
private theorem slots_power (a : WSlope.Exponents (Fin n) d) :
    power (slots a) = WSlope.box (Fin n) d a := by
  rw [power, ← Equiv.sum_comp (finProdFinEquiv (m := n) (n := d)), Fintype.sum_prod_type]
  apply Finsupp.ext
  intro i
  simp only [Finsupp.finset_sum_apply, slots, Equiv.symm_apply_apply, WSlope.box_apply]
  rw [Fintype.sum_eq_single i]
  · have h (j : Fin d) :
        label (if j.val < (a i).val then some i else none) i =
          if j.val < (a i).val then 1 else 0 := by
      split <;> simp [label]
    simp only [h]
    exact count_initial (a i)
  · intro l hl
    apply Finset.sum_eq_zero
    intro j _
    split <;> simp [label, Ne.symm hl]

/-- Bound on the height of a translated coefficient, including its denominator. -/
def laneHeight (n d B : ℕ) :=
  let c := 2 + n*B
  let v := 2 + (n*d)*c
  v + 2 + n*d + 2 + (d+1)*n + v

section Height

open Cost

variable {K : Type} [Field K] {H : K → ℕ} [Work H k] {B : ℕ}
    {g : Poly n k} {θ : Fin n → k}

private theorem slot_limit {z : k} (hz : Limited H (2+n*B) z)
    (hθ : ∀ i, Limited H (2+n*B) (z * θ i))
    (e : Option (Fin n)) (b : Bool) :
    Limited H (2+n*B) (z * evalPart θ e b) := by
  cases b with
  | true => simpa [evalPart] using hz
  | false =>
    cases e with
    | none => exact Limited.scaled_zero _ (Nat.le_add_right ..)
    | some i => exact hθ i

private theorem slot_numerator {z : k} (hz : Limited H (2+n*B) z)
    (hθ : ∀ i, Limited H (2+n*B) (z * θ i))
    (p : Weight n) (μ j : ℤ) (β : Mon n) (a : WSlope.Exponents (Fin n) d) :
    Limited H (2+(n*d)*(2+n*B)+2+n*d)
      (z^(n*d) * lane p μ j θ β (monomial (WSlope.box (Fin n) d a) 1)) := by
  rw [← slots_power, lane_monomial, shift_choice_coeff]
  split
  · apply Limited.scaled_sum _ (bool_bound (n*d))
    intro b
    split
    · exact Limited.scaled_prod _ fun _ => slot_limit hz hθ _ _
    · exact Limited.scaled_zero _ (by omega)
  · exact Limited.scaled_zero _ (by omega)

/-- Expanding the whole coefficient box makes the bound independent
of the size and shape of the support. The scalar evaluator never uses
this expansion. -/
private theorem lane_numerator {z : k} (hz : Limited H (2+n*B) z)
    (hθ : ∀ i, Limited H (2+n*B) (z * θ i))
    (hd : ∀ i, degreeOf i g ≤ d) (hg : Binary g)
    (p : Weight n) (μ j : ℤ) (β : Mon n) :
    Limited H (2+(n*d)*(2+n*B)+2+n*d+2+(d+1)*n)
      (z^(n*d) * lane p μ j θ β g) := by
  have hcard : Fintype.card (WSlope.Exponents (Fin n) d) ≤ 2^((d+1)*n) :=
    functions_bound n (Fin (d+1)) (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le)
  rw [← WSlope.pack_unpack _ _ (WSlope.Global.inside_box g hd), WSlope.pack, lane_sum]
  apply Limited.scaled_sum _ hcard
  intro a
  unfold WSlope.unpack
  rcases hg (WSlope.box (Fin n) d a) with he|he
  · have he' : lane p μ j θ β 0 = 0 := by
      simpa using lane_scalar p μ j θ β (0 : k) 0
    rw [he, map_zero, he']
    exact Limited.scaled_zero _ (by omega)
  · rw [he]
    exact slot_numerator hz hθ p μ j β a

/-- A single bound works for all slices of a binary polynomial. -/
theorem lane_bound (hd : ∀ i, degreeOf i g ≤ d) (hg : Binary g)
    (hθ : ∀ i, hgt H (θ i) ≤ B)
    (p : Weight n) (μ j : ℤ) (β : Mon n) :
    hgt H (lane p μ j θ β g) ≤ laneHeight n d B := by
  obtain ⟨z,hz,hn,hm,hv⟩ := hgt_clear H θ hθ
  simp only [Fintype.card_fin] at hm hv
  have hu : Limited H (2+n*B) z := ⟨hz,hm⟩
  have ht := lane_numerator hu (fun i => ⟨(hv i).1,(hv i).2⟩) hd hg p μ j β
  have hs := (hgt_div H _ _).trans (Nat.add_le_add ht.small (hu.power (n*d)).small)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hn)] at hs
  exact hs

theorem cell_bound (hd : ∀ i, degreeOf i g ≤ d) (hg : Binary g)
    (hθ : ∀ i, hgt H (θ i) ≤ B)
    (a : ℕ) (p : Weight n) (s : State n k) (j : Fin s.prec.toNat)
    (α : WSlope.Global.SparseIndex a d (Fin n)) :
    hgt H ((RCost.view a d g p s θ).table j α) ≤ laneHeight n d B :=
  lane_bound hd hg hθ p s.mu j.val (WSlope.box (Fin n) d α.val)

end Height

end SEDC.Compute

end
