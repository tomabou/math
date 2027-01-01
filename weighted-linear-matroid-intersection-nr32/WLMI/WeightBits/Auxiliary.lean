import WLMI.WeightBits.Sums
import WLMI.WeightBits.Prices

/-!
# Auxiliary rational computations

The coloring calculation uses factors 0, 1 and the probability of missing
a fixed color. The forest calculation uses integral lengths and widths and
two quotients. None of the conclusions use the success event of a trial.
-/

namespace WLMI.WeightBits

variable {ι κ : Type*} {q k b d : ℕ}

theorem AtDen.prod_finset (s : Finset ι) {f : ι → ℚ}
    (h : ∀ i ∈ s, AtDen d b (f i)) :
    AtDen (d^s.card) (b*s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Nat.mul_zero]
    exact AtDen.one (by decide)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      pow_succ, Nat.mul_succ, mul_comm (f i)]
    exact (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).mul
      (h i (Finset.mem_insert_self ..))

/-- Missing-color probability. At zero palette size the totalized inverse
returns zero, which is handled separately in the risk bound. -/
def miss (q : ℕ) : ℚ := ((q : ℚ) - 1) / q

theorem miss_atDen (hq : 0 < q) (hk : q ≤ 2^k) : AtDen q k (miss q) := by
  refine ⟨(q : ℤ) - 1, ?_, ?_⟩
  · omega
  · have hp : (q : ℚ) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hq)
    rw [miss,div_mul_cancel₀ _ hp,Int.cast_sub,Int.cast_natCast,Int.cast_one]

def Factor (q : ℕ) (x : ℚ) : Prop := x = 0 ∨ x = 1 ∨ x = miss q

theorem Factor.atDen {x : ℚ} (h : Factor q x) (hq : 0 < q) (hk : q ≤ 2^k) :
    AtDen q k x := by
  rcases h with rfl | rfl | rfl
  · exact AtDen.zero ..
  · exact AtDen.one hk
  · exact miss_atDen hq hk

/-- A partial sum of products over a common set of slots. Padding a
shorter product with ones and replacing a cleared term by zero is allowed.
The statement includes all prefixes and arbitrary color assignments. -/
theorem risk_height (s : Finset ι) (t : Finset κ) (f : ι → κ → ℚ)
    (h : ∀ i ∈ s, ∀ j ∈ t, Factor q (f i j)) (hq : 0 < q) (hk : q ≤ 2^k) :
    Height (∑ i ∈ s, ∏ j ∈ t, f i j) (k*t.card + s.card) := by
  have he : ∀ i ∈ s, AtDen (q^t.card) (k*t.card) (∏ j ∈ t, f i j) :=
    fun i hi => AtDen.prod_finset _ (fun j hj => (h i hi j hj).atDen hq hk)
  apply (AtDen.sum_finset s he).height (Nat.pow_pos hq)
  rw [Nat.pow_add,Nat.pow_mul]
  exact (Nat.pow_le_pow_left hk _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

/-- Even an invalid zero palette cannot cause large values. -/
theorem risk_zero_height (s : Finset ι) (t : Finset κ) (f : ι → κ → ℚ)
    (h : ∀ i ∈ s, ∀ j ∈ t, Factor 0 (f i j)) :
    Height (∑ i ∈ s, ∏ j ∈ t, f i j) s.card := by
  have hm : miss 0 = 0 := by simp [miss]
  have he : ∀ i ∈ s, ∀ j ∈ t, Factor 1 (f i j) := by
    intro i hi j hj
    rcases h i hi j hj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (h.trans hm)
  simpa using risk_height (k:=0) s t f he (by decide) (by decide)

/-- In a forest sweep, U is the sum of positive integral edge lengths,
B is the integer 96b, and J is the integer 4j. -/
theorem forest_rates {U B J : ℚ} (hu : Height U k) (hb : Height B k) (hj : Height J k) :
    Height (U/B) (k+k) ∧ Height (J/(U/B)) (k+(k+k)) :=
  ⟨hu.div hb,hj.div (hu.div hb)⟩

/-- The alternative calculation for a zero exception budget. -/
theorem forest_full {L : ℚ} (hl : Height L k) :
    Height L⁻¹ k ∧ Height (L*L) (k+k) :=
  ⟨hl.inv,hl.mul hl⟩

/-- Volumes start at one and increase by (arrival - previous)*width.
Inputs here are on the common scale d. Widths are integral. The statement
also allows a last fractional arrival obtained by clipping at the radius. -/
theorem volume_height (s : Finset ι) {x y w : ι → ℚ}
    (hx : ∀ i ∈ s, AtDen d b (x i)) (hy : ∀ i ∈ s, AtDen d b (y i))
    (hw : ∀ i ∈ s, AtDen 1 k (w i)) (hd : 0 < d) (hb : d ≤ 2^b) :
    Height (1 + ∑ i ∈ s, (x i - y i) * w i) (b+1+k+s.card+1) := by
  have ht : ∀ i ∈ s, AtDen d (b+1+k) ((x i - y i) * w i) := by
    intro i hi
    simpa only [Nat.mul_one] using ((hx i hi).sub (hy i hi)).mul (hw i hi)
  have hd' : d ≤ 2^(b+1+k+s.card) :=
    hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply ((AtDen.one hd').add (AtDen.sum_finset _ ht)).height hd
  exact hd'.trans (Nat.pow_le_pow_right (by decide) (by omega))

end WLMI.WeightBits
