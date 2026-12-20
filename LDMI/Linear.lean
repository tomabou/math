import LDMI.Sets
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

/-! Principal nonsingularity on an ambient set of coordinates.
Zero extension makes submatrices, deletions and pivots use the same indices. -/

open Finset
open scoped symmDiff
namespace LDMI
abbrev Mat (V K : Type*) := V → V → K

variable {K V : Type*} [Field K] {A B : Mat V K} {x y : V}

structure Alt (A : Mat V K) : Prop where
  diag : ∀ x, A x x = 0
  skew : ∀ x y, A x y = -A y x

def Edge (A : Mat V K) (x y : V) := A x y ≠ 0

theorem Alt.flip (a : Alt A) (e : Edge A x y) : Edge A y x := by
  unfold Edge at *
  rwa [a.skew, neg_ne_zero]

theorem Alt.ne (a : Alt A) (e : Edge A x y) : x ≠ y := by
  rintro rfl; exact e (a.diag x)

variable [Fintype V] {s t : Finset V} {v z : V → K}

def mv (A : Mat V K) (v : V → K) (i : V) : K := ∑ j, A i j * v j
def Supp (s : Finset V) (v : V → K) : Prop := ∀ i, i ∉ s → v i = 0
def Null (A : Mat V K) (s : Finset V) (v : V → K) : Prop :=
  Supp s v ∧ ∀ i ∈ s, mv A v i = 0
def Reg (A : Mat V K) (s : Finset V) : Prop := ∀ v, Null A s v → ∀ i, v i = 0

theorem mv_zero (A : Mat V K) (h : ∀ i, v i = 0) (i : V) : mv A v i = 0 := by
  simp [mv, h]

theorem mv_sub (A : Mat V K) (v z : V → K) (r : K) (i : V) :
    mv A (fun j => v j - r * z j) i = mv A v i - r * mv A z i := by
  simp only [mv, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem mv_sum (A : Mat V K) (h : Supp s v) (i : V) :
    mv A v i = ∑ j ∈ s, A i j * v j := by
  exact (sum_subset (subset_univ s) fun j _ hj => by rw [h j hj, mul_zero]).symm

theorem mv_congr (h : Supp s v) (e : ∀ j ∈ s, A x j = B y j) :
    mv A v x = mv B v y := by
  rw [mv_sum _ h, mv_sum _ h]
  exact sum_congr rfl fun j hj => by rw [e j hj]

theorem mv_vanish (h : Supp s v) (e : ∀ j ∈ s, A x j = 0) : mv A v x = 0 := by
  rw [mv_sum _ h]
  exact sum_eq_zero fun j hj => by rw [e j hj, zero_mul]

theorem Reg.congr (h : Reg A s) (e : ∀ i ∈ s, ∀ j ∈ s, B i j = A i j) :
    Reg B s := by
  rintro v ⟨hs,hv⟩
  exact h v ⟨hs, fun i hi => (mv_congr hs (e i hi)).symm.trans (hv i hi)⟩

theorem reg_congr (e : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j) :
    Reg A s ↔ Reg B s :=
  ⟨fun h => h.congr fun i hi j hj => (e i hi j hj).symm, fun h => h.congr e⟩

omit [Fintype V] in
theorem Supp.mono (h : Supp s v) (sub : s ⊆ t) : Supp t v :=
  fun i hi => h i (fun e => hi (sub e))

@[simp] theorem reg_empty (A : Mat V K) : Reg A ∅ :=
  fun _ h i => h.1 i (by simp)

/-- No division by two. The diagonal is treated separately by the involution. -/
theorem Alt.quad (a : Alt A) (v : V → K) : ∑ i, v i * mv A v i = 0 := by
  simp only [mv, mul_sum]
  rw [← sum_product']
  refine sum_involution (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    change v i * (A i j * v j) + v j * (A j i * v i) = 0
    rw [a.skew i j, neg_mul, mul_neg, neg_add_eq_zero]
    ac_rfl
  · rintro ⟨i,j⟩ _ h e
    have : j = i := congrArg Prod.fst e
    subst j
    simp [a.diag] at h
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨i,j⟩ _
    rfl

theorem Alt.orth (a : Alt A) (v z : V → K) :
    ∑ i, v i * mv A z i = - ∑ i, z i * mv A v i := by
  simp only [mv, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [a.skew i j, neg_mul, mul_neg]
  congr 1
  ac_rfl

theorem Alt.orth_zero (a : Alt A) (hs : Supp s v) (hz : ∀ i ∈ s, mv A z i = 0) :
    ∑ i, z i * mv A v i = 0 := by
  rw [a.orth z v, neg_eq_zero]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [hz i hi]
  · simp [hs i hi]

variable [DecidableEq V]

def basis (x : V) (i : V) : K := if i = x then 1 else 0

@[simp] theorem mv_basis (A : Mat V K) (x i : V) : mv A (basis x) i = A i x := by
  simp [mv, basis]

theorem mv_bump (A : Mat V K) (v : V → K) (x : V) (r : K) (i : V) :
    mv A (fun j => v j + if j = x then r else 0) i = mv A v i + A i x * r := by
  simp [mv, mul_add, sum_add_distrib]

theorem Reg.row (h : Reg A s) (a : Alt A) (hx : x ∈ s) :
    ∃ j ∈ s, Edge A x j := by
  by_contra! e
  have hn : Null A s (basis x) := by
    constructor
    · intro i hi
      exact if_neg (by grind)
    · intro i hi
      rw [mv_basis, a.skew, neg_eq_zero]
      exact not_not.mp (e i hi)
  simpa [basis] using h _ hn x

theorem reg_two (a : Alt A) : Reg A {x,y} ↔ Edge A x y := by
  constructor
  · intro h
    obtain ⟨j,hj,ej⟩ := h.row a (mem_insert_self ..)
    have := a.ne ej
    have : j = y := by grind
    exact this ▸ ej
  · intro h v hv i
    have n := a.ne h
    have hx := hv.2 x (by simp)
    have hy := hv.2 y (by simp)
    rw [mv_sum _ hv.1, sum_insert (by simpa), sum_singleton, a.diag, zero_mul, zero_add] at hx
    rw [mv_sum _ hv.1, sum_insert (by simpa), sum_singleton, a.diag, zero_mul, add_zero] at hy
    by_cases hi : i ∈ ({x,y} : Finset V)
    · simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (mul_eq_zero.mp hy).resolve_left (a.flip h)
      · exact (mul_eq_zero.mp hx).resolve_left h
    · exact hv.1 _ hi

/-- If all residual equations vanish on the support except possibly row x,
that row times coordinate x is zero. -/
theorem Alt.one_row (a : Alt A) (hs : Supp s v)
    (h : ∀ i ∈ s, i ≠ x → mv A v i = 0) :
    v x * mv A v x = 0 := by
  have e := a.quad v
  rw [sum_eq_single_of_mem x (mem_univ x)] at e
  · exact e
  · intro i _ hi
    by_cases hv : i ∈ s
    · simp [h i hv hi]
    · simp [hs i hv]

theorem Alt.null_insert (a : Alt A) (hz : Null A t z)
    (hv : Null A (insert x t) v) (h : mv A z x ≠ 0) : v x = 0 := by
  have e := a.orth_zero hz.1 (fun i hi => hv.2 i (mem_insert_of_mem hi))
  rw [sum_eq_single_of_mem x (mem_univ x)] at e
  · exact (mul_eq_zero.mp e).resolve_right h
  · intro i _ hi
    by_cases ht : i ∈ t
    · simp [hz.2 i ht]
    · simp [hv.1 i (by grind)]

omit [Fintype V] in
theorem Supp.of_insert (hv : Supp (insert x t) v) (hx : v x = 0) : Supp t v :=
  fun i hi => if h : i = x then h.symm ▸ hx else hv i (by grind)

omit [Fintype V] in
theorem Supp.of_erase (hv : Supp s v) (hx : v x = 0) : Supp (s.erase x) v :=
  fun i hi => if h : i = x then h.symm ▸ hx else hv i (by grind)

omit [DecidableEq V] in
theorem Null.adjust (hv : Null A s v) (hz : Null A s z) (r : K) :
    Null A s (fun i => v i - r * z i) :=
  ⟨fun i hi => by simp [hv.1 i hi, hz.1 i hi],
   fun i hi => by rw [mv_sub, hv.2 i hi, hz.2 i hi, mul_zero, sub_self]⟩

end LDMI
