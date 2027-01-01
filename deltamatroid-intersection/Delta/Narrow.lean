module

public import Delta.RowRecursion

/-! Splitting low columns from high columns, dividing the latter by z^h,
and accounting for their shifts without subtracting truncated degrees. -/
@[expose] public section

namespace Delta
open Matrix Polynomial View Sum
noncomputable section

variable {W F : Type*} [Field F] {r : Rate} {D n h S : ℕ}
    {I J L R K : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R] [Fintype K]

theorem mass_split (δ : J → ℕ) (e : L ⊕ R ≃ J) :
    mass (δ ∘ e ∘ inl) + mass (δ ∘ e ∘ inr) = mass δ := by
  have he := mass_equiv δ e
  rw [mass, Fintype.sum_sum_type] at he
  exact he

theorem mass_high {t : R → ℕ} (hi : ∀ i, h ≤ t i) :
    mass (fun i => t i - h) + Fintype.card R * h = mass t := by
  rw [← mass_add]
  exact congrArg mass (funext fun i => Nat.sub_add_cancel (hi i))

structure Narrow (n S h : ℕ) (u : L → ℕ) (v : R → ℕ) : Prop where
  count : 2 * Fintype.card R ≤ 3*n
  budget : mass u + mass v + Fintype.card R * h ≤ S + n*h

namespace Narrow
variable {u : L → ℕ} {v : R → ℕ}

theorem make (t : R → ℕ) (ht : ∀ i, h ≤ t i)
    (hd : mass u + mass t ≤ S + n*h) (hn : 0 < n) (he : h = precision n S) :
    Narrow n S h u (fun i => t i - h) := by
  have hh := precision_size hn S
  rw [← he] at hh
  have hu := mass_high ht
  refine ⟨Nat.le_of_mul_le_mul_right ?_ hh.1, by omega⟩
  rw [Nat.mul_assoc 2, Nat.mul_assoc 3]
  omega

theorem cost (q : Narrow n S h u v) (hwide : n ≤ Fintype.card R) : mass v ≤ S := by
  have := Nat.mul_le_mul_right h hwide
  have := q.budget
  omega

theorem lift (q : Narrow n S h u v) (a : K → ℕ)
    (hc : Fintype.card R = n + Fintype.card K) (ha : mass a ≤ mass v) :
    mass (Sum.elim u fun i => a i + h) ≤ S := by
  have hh := q.budget
  rw [hc,Nat.add_mul] at hh
  rw [mass_pair,mass_add]
  omega

end Narrow

omit [Fintype I] [Fintype R] in
theorem Bound.after {A : Matrix I R F[X]} {t : R → ℕ} (b : Bound A 0 t) (h : ℕ) :
    Bound (A.map (skip h)) 0 fun i => t i - h := by
  intro i j _
  rw [map_apply, skip_degree, Pi.zero_apply, zero_add]
  exact Nat.sub_le_sub_right (b i j).erase h

omit [Fintype R] [Fintype K] in
theorem Bound.back {A : Matrix R K F[X]} {t : R → ℕ} {a : K → ℕ} (ht : ∀ i, h ≤ t i)
    (b : Bound A (fun i => t i - h) a) :
    Bound A t (fun i => a i + h) := by
  have he : (fun i => t i - h + h) = t := funext fun i => Nat.sub_add_cancel (ht i)
  have := b.translate h
  rwa [he] at this

omit [Fintype L] [Fintype K] [Fintype J] in
theorem Bound.cols {A : Matrix J L F[X]} {B : Matrix J K F[X]} {s u v}
    (a : Bound A s u) (b : Bound B s v) :
    Bound (fromCols A B) s (Sum.elim u v) := by
  rintro i (j|j)
  · exact a i j
  · exact b i j

end
end Delta
