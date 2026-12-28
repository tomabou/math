import WeightedEdmonds.Local.Coverage

/-!
# Uniform selection of widths and test degrees

The field K and number m of labels only occur in the returned blueprint.
All numerical constants are chosen from the rank bound, the size of a
block and the degree floor for its universal relations.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open WeightedCube.Carrier WScaling.Change.Search Weighted.Budget WeightedCube.Carrier.Plan.Assignment

def degree (d floor t : ℕ) := max floor (Weighted.Chart.testDegree (entries d t) d)

def sizes (s d floor : ℕ) := sequence d (s+1) (degree d floor)

theorem sizes_grow (s d floor i : ℕ) :
    sizes s d floor i + sizes s d floor i < sizes s d floor (i+1) := grow _ _ _ _

theorem sizes_mono (s d floor : ℕ) : Monotone (sizes s d floor) := mono _ _ _

theorem entries_mono (d : ℕ) : Monotone (entries d) :=
  fun _ _ h ↦ Nat.add_le_add (Nat.pow_le_pow_right (Nat.succ_pos _) h) h

theorem degree_mono (d floor : ℕ) (hd : 1 ≤ d) : Monotone (degree d floor) := by
  intro i j h
  have he := entries_mono d h
  exact max_le_max le_rfl (Nat.mul_le_mul (Nat.factorial_le he)
    (Nat.pow_le_pow_right hd (Nat.sub_le_sub_right he 1)))

def changes (d floor t : ℕ) :=
  rows d (degree d floor) t * degree d floor t

abbrev schema (s d floor : ℕ) :=
  Weighted.Falling.Rows.model (d+1) s (sizes s d floor) (changes d floor) (sizes_mono s d floor)

def limit (s d floor : ℕ) := sizes s d floor (schema s d floor).depth

def scanWidth (s d floor : ℕ) :=
  max (schema s d floor).cutoff (entries d (limit s d floor))

def blueprint (K : Type) [Field K] (m s d floor : ℕ) (hd : 1 ≤ d) : Blueprint m d K where
  positive := hd
  limit := limit s d floor
  width := scanWidth s d floor
  B := degree d floor
  large := by
    intro i
    change Weighted.Chart.testDegree (Fintype.card (Slot.Entry (n := d) (cuts i))) d ≤
      degree d floor (cuts i).card
    rw [entry_card]
    exact le_max_right _ _
  small := by
    intro i
    change Fintype.card (Slot.Entry (n := d) (cuts i)) ≤ scanWidth s d floor
    rw [entry_card]
    exact (entries_mono d (cuts_le i)).trans (le_max_right _ _)

theorem degree_floor (d floor t : ℕ) : floor ≤ degree d floor t := le_max_left ..

end Weighted.Capacity

end

/-!
# The true polynomial behind a retained word

An arbitrary range of old digits may be retained. No invertibility
assumption at the numerical point enters the presentation.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open MvPolynomial Weighted.Gauss WScaling.Polynomial WScaling.Change WScaling.Change.Search
open WScaling.Interface WSlope.High WeightedCube.Carrier
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {m d N s floor : ℕ}
    {F : Poly m k} {p : WScaling.Weight m} {v : WScaling.State m k}
    (l : Series r T)

theorem norm_agrees (u : Valuation K Γ) (P : Poly m K) :
    (Gauge.ofVal u).gauss P = norm u P := rfl

theorem unit_old (hv : WScaling.Valid (terms F) p v) : norm u (actual l F p v) = 1 := by
  have h := valid_norm u l.nz l.small (l.mapped_coeffs F) (l.raised_valid hv)
  rw [norm_agrees] at h
  simp only [Series.raised] at h
  exact h

theorem agrees [Algebra k K] (ha : algebraMap k K = l.base) (hv : WScaling.Valid (terms F) p v)
    (P : ℕ) : norm u (actual l F p v - truncated T (current F p v.mu P)) ≤ u (T ^ P) := by
  have ht : norm u (truncated T (current F p v.mu P) - actual l F p v) ≤ u (T ^ P) :=
    combination_close l ha hv P
  apply (norm_le_iff u).mpr
  intro i
  have hi := (norm_le_iff u).mp ht i
  rw [coeff_sub,u.map_sub_swap,← coeff_sub]
  exact hi

theorem real_chart [Infinite K] (M : Square N k) (A : Fin m → Square N k)
    (ha : ∀ i, (A i).rank ≤ d) (p : WScaling.Weight m) (v : WScaling.State m k)
    (S R : Finset (Fin m)) (b : Fin m → K) :
    Nonempty (WeightedCube.Vars.Presentation
      (pureRows S R d b (actual l (pencil M A).det p v))
      (response d S.card) (orbit d S.card)) := by
  rw [pureRows_eq]
  exact scaled S R l.base T p v.mu M A ha b

end Weighted.Capacity

end
