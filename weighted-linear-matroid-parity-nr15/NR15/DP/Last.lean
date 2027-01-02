import NR15.DP.Order

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

/-- Conditions on active columns after removal of unreachable rows. -/
def Triangle (R V : Finset ℕ) (A : Columns F) : Prop :=
  ∀ j ∈ V, ∀ i ∈ R, j ≤ i → A j i = 0

def Present (R : Finset ℕ) (a : Col F) : Prop := ∃ i ∈ R, a i ≠ 0

def Alive (R V : Finset ℕ) (A : Columns F) : Prop := ∀ j ∈ V, Present R (A j)

def Early (P : Finset ℕ) (i : ℕ) : Prop := ∀ j ∈ P, j < i

theorem read_single (hi : i ∈ P) (a : Col F) : read P (Pi.single i 1) a = a i := by
  unfold read
  rw [sum_eq_single_of_mem _ hi,Pi.single_eq_same,one_mul]
  intro k _ ne
  rw [Pi.single_eq_of_ne ne,zero_mul]

theorem read_update (ni : i ∉ P) (x a : Col F) (s : F) :
    read (insert i P) (Function.update x i s) a = s * a i + read P x a := by
  unfold read
  rw [sum_insert ni,Function.update_self]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun e => ni (e ▸ hj))])

theorem read_insert (ni : i ∉ P) (x a : Col F) :
    read (insert i P) x a = x i * a i + read P x a := sum_insert ni

theorem Pair.touches (h : Pair V A a b P) (g : Triangle R V A) (pr : P ⊆ R)
    (hi : i ∈ P) (big : ∀ j ∈ P, j ≤ i) : a i ≠ 0 ∨ b i ≠ 0 := by
  by_contra! z
  have w := h.inject (Pi.single i 1)
    (by
      intro j hj
      rw [read_single hi]
      exact g _ (mem_inter.mp hj).2 i (pr hi) (big _ (mem_inter.mp hj).1))
    ((read_single hi a).trans z.1) ((read_single hi b).trans z.2)
  exact one_ne_zero ((Pi.single_eq_same i 1).symm.trans (w _ hi))

theorem Inside.touches (h : Inside A f a t P) (g : Triangle R V A) (pr : P ⊆ R)
    (pv : P ⊆ V) (hi : i ∈ P) (big : ∀ j ∈ P, j ≤ i) : a i ≠ 0 := by
  intro z
  have w := h (Pi.single i 1) 0
    (by
      intro j hj
      rw [mul_zero,zero_add,read_single hi]
      exact g _ (pv hj) i (pr hi) (big _ hj))
    (by rw [mul_zero,zero_add,read_single hi,z])
  exact one_ne_zero ((Pi.single_eq_same i 1).symm.trans (w.2 _ hi))

theorem Pair.below (h : Pair V A a b P) (g : Triangle R V A) (pr : P ⊆ R)
    (end_ : ∀ k ∈ R, i ≤ k → a k = 0 ∧ b k = 0) : Early P i := by
  intro k hk
  let j := P.max' ⟨k,hk⟩
  have hj : j ∈ P := max'_mem _ _
  have mx : ∀ t ∈ P, t ≤ j := fun t ht => P.le_max' t ht
  refine lt_of_le_of_lt (mx k hk) (lt_of_not_ge ?_)
  intro l
  have z := end_ j (pr hj) l
  exact (h.touches g pr hj mx).elim (· z.1) (· z.2)

theorem Inside.below (h : Inside A f a t P) (g : Triangle R V A) (pr : P ⊆ R)
    (pv : P ⊆ V) (end_ : ∀ k ∈ P, i ≤ k → a k = 0) : Early P i := by
  intro k hk
  let j := P.max' ⟨k,hk⟩
  have hj : j ∈ P := max'_mem _ _
  have mx : ∀ u ∈ P, u ≤ j := fun u hu => P.le_max' u hu
  exact lt_of_le_of_lt (mx k hk) (lt_of_not_ge fun e => h.touches g pr pv hj mx (end_ _ hj e))

theorem Early.notMem (h : Early P i) : i ∉ P :=
  fun z => lt_irrefl i (h i z)

theorem Early.erase (h : Early P (i+1)) : Early (P.erase i) i := by
  intro j hj
  have ⟨n,v⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (Nat.le_of_lt_succ (h j v)) n

theorem Early.zero (h : Early P i) (g : Triangle R V A) (hi : i ∈ R) (hv : i ∈ V)
    (pv : P ⊆ V) : ∀ j ∈ insert i P, A j i = 0 := by
  intro j hj
  rcases mem_insert.mp hj with rfl|z
  · exact g _ hv _ hi le_rfl
  exact g _ (pv z) _ hi (h _ z).le

theorem Inside.base : Inside A f a t ∅ ↔ t ≠ 0 := by
  constructor
  · intro h v
    exact one_ne_zero (h 0 1 (by simp) (by simp [v,read])).1
  · intro h x z _ e
    simp only [read,sum_empty,add_zero] at e
    exact ⟨(mul_eq_zero.mp e).resolve_left h,fun _ hi => False.elim (notMem_empty _ hi)⟩

end NR15.DP
