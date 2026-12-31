import Rank2.Reach.Contract

/-! Two-dimensional proportionality, valid over arbitrary fields.
Collinearity is expressed by scalar equalities, so dropping a rank
under specialization is harmless. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {a b c : I → K}

def Parallel (a b : I → K) := ∀ i j, a i * b j = a j * b i

theorem Parallel.refl (a : I → K) : Parallel a a := fun i j => mul_comm _ _
theorem Parallel.zero (a : I → K) : Parallel a 0 := by simp [Parallel]
theorem Parallel.symm (h : Parallel a b) : Parallel b a := fun i j =>
  (mul_comm ..).trans ((h j i).trans (mul_comm ..))

theorem Parallel.mult (ha : a ≠ 0) : Parallel a b ↔ ∃ t : K, b = t • a := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    change a i ≠ 0 at hi
    refine ⟨b i / a i, funext fun j => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,
      h i j,mul_comm]
  · rintro ⟨t,rfl⟩
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem Parallel.trans (h : Parallel a b) (h' : Parallel b c) (hb : b ≠ 0) : Parallel a c := by
  obtain ⟨t,rfl⟩ := (mult hb).mp h.symm
  obtain ⟨u,rfl⟩ := (mult hb).mp h'
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem Parallel.smul (h : Parallel a b) (t : K) : Parallel a (t • b) := by
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ t,h i j]

theorem Parallel.sum {U : Type} [Fintype U] {v : U → I → K}
    (h : ∀ i, Parallel a (v i)) : Parallel a (∑ i, v i) := by
  intro i j
  simp only [Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => h k i j

theorem Parallel.map (f : K →+* F) :
    Parallel (f ∘ a) (f ∘ b) ↔ Parallel a b := by
  simp only [Parallel,Function.comp_apply,← map_mul,f.injective.eq_iff]

theorem Parallel.forced (h : Parallel a c) (h' : Parallel b c) (hne : ¬ Parallel a b) : c = 0 :=
  by_contra fun hc => hne (h.trans h'.symm hc)

theorem Parallel.relation (x y : K) (h : ∀ i, a i*x + b i*y = 0) (hn : x ≠ 0 ∨ y ≠ 0) :
    Parallel a b := by
  intro i j
  rcases hn with hx|hy
  · apply mul_right_cancel₀ hx
    linear_combination b j * h i - b i * h j
  · apply mul_right_cancel₀ hy
    linear_combination a i * h j - a j * h i

theorem Parallel.rank_le [Fintype J] (A : Matrix I J K) (ha : a ≠ 0)
    (h : ∀ j, Parallel a (A.col j)) : A.rank ≤ 1 := by
  choose t ht using fun j => (mult ha).mp (h j)
  let L := Matrix.replicateCol Unit a
  let R := Matrix.replicateRow Unit t
  have he : A = L*R := by
    ext i j
    change A.col j i = _
    rw [ht]
    simp [L,R,Matrix.mul_apply,mul_comm]
  rw [he]
  exact (Matrix.rank_mul_le_left ..).trans (by simpa using Matrix.rank_le_card_width L)

end Rank2.Reach
