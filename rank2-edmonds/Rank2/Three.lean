import Rank2.Rank

/-! Interpolation with two moving columns. The third test replaces both
columns by their leading parts. No third field element is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Three
open Matrix

variable {K I J : Type} [Field K] {x : K}

def weight (x : K) (k : ℕ) : K := if k = 2 then x*(x-1) else 0

theorem product [DecidableEq J] [Fintype J] {s : Finset J}
    {m a b c : J → K} (hs : s.card ≤ 2)
    (hin : ∀ j ∈ s, m j = a j + x*c j ∧ b j = a j + c j)
    (hout : ∀ j ∉ s, m j = a j ∧ b j = a j ∧ c j = a j) :
    (∏ j, m j) = (1-x)*(∏ j, a j) + x*(∏ j, b j) + weight x s.card*(∏ j, c j) := by
  have h : (∏ j ∈ s, m j) = (1-x)*(∏ j ∈ s, a j) +
      x*(∏ j ∈ s, b j) + weight x s.card*(∏ j ∈ s, c j) := by
    rcases show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega with he | he | he
    · rw [Finset.card_eq_zero.mp he]
      simp [weight]
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
      obtain ⟨hu,hv⟩ := hin i (by simp)
      simp [weight,hu,hv]
      ring
    · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp he
      obtain ⟨hi,hi'⟩ := hin i (by simp)
      obtain ⟨hj,hj'⟩ := hin j (by simp)
      rw [he]
      simp [hij,weight,hi,hj,hi',hj']
      ring
  have hm : (∏ j ∈ sᶜ, m j) = ∏ j ∈ sᶜ, a j :=
    Finset.prod_congr rfl fun j hj => (hout j (Finset.mem_compl.mp hj)).1
  have hb : (∏ j ∈ sᶜ, b j) = ∏ j ∈ sᶜ, a j :=
    Finset.prod_congr rfl fun j hj => (hout j (Finset.mem_compl.mp hj)).2.1
  have hc : (∏ j ∈ sᶜ, c j) = ∏ j ∈ sᶜ, a j :=
    Finset.prod_congr rfl fun j hj => (hout j (Finset.mem_compl.mp hj)).2.2
  rw [← s.prod_mul_prod_compl m, ← s.prod_mul_prod_compl a,
    ← s.prod_mul_prod_compl b, ← s.prod_mul_prod_compl c,h,hm,hb,hc]
  ring

structure Changes (s : Finset J) (x : K) (M A B C : Matrix I J K) : Prop where
  card : s.card ≤ 2
  inside : ∀ i j, j ∈ s → M i j = A i j + x*C i j ∧ B i j = A i j + C i j
  outside : ∀ i j, j ∉ s → M i j = A i j ∧ B i j = A i j ∧ C i j = A i j

theorem determinant [DecidableEq I] [Fintype I] {s : Finset I}
    {M A B C : Matrix I I K} (h : Changes s x M A B C) :
    M.det = (1-x)*A.det + x*B.det + weight x s.card*C.det := by
  simp only [Matrix.det_apply',Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he := product (m := fun j => M (σ j) j) (a := fun j => A (σ j) j)
    (b := fun j => B (σ j) j) (c := fun j => C (σ j) j) (x := x) h.card
      (fun j => h.inside (σ j) j) (fun j => h.outside (σ j) j)
  rw [he]
  ring

variable [Fintype I] [Fintype J]
    {s : Finset J} {M A B C : Matrix I J K}

theorem three_ranks (h : Changes s x M A B C) :
    M.rank ≤ A.rank ∨ M.rank ≤ B.rank ∨ M.rank ≤ C.rank := by
  classical
  obtain ⟨f,g,hfg⟩ := exists_minor M
  have hgi : Function.Injective g := by
    intro i j he
    by_contra hn
    exact hfg (Matrix.det_zero_of_column_eq hn fun k => by simp [he])
  let t := Finset.univ.filter fun j => g j ∈ s
  have ht (j : Fin M.rank) : j ∈ t ↔ g j ∈ s := by simp [t]
  have hsub : Changes t x (M.submatrix f g) (A.submatrix f g)
      (B.submatrix f g) (C.submatrix f g) := by
    refine ⟨?_,fun i j hj => h.inside _ _ ((ht j).mp hj),
      fun i j hj => h.outside _ _ (mt (ht j).mpr hj)⟩
    exact (Finset.card_le_card_of_injOn g (fun j hj => (ht j).mp hj) hgi.injOn).trans h.card
  by_cases ha : (A.submatrix f g).det = 0
  · by_cases hb : (B.submatrix f g).det = 0
    · right; right
      apply minor_le (i := f) (j := g)
      intro hc
      exact hfg (by rw [determinant hsub,ha,hb,hc]; simp)
    · exact Or.inr (Or.inl (minor_le hb))
  · exact Or.inl (minor_le ha)

end Rank2.Three
