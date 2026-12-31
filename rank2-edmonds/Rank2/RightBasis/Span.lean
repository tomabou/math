import Rank2.Priority.Order

/-! Compressing the variable family by its linear span is valid even
over a finite field. The substitution is a map of polynomial rings. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.RightBasis
open Pencil MvPolynomial Submodule
variable {n p m d : ℕ} {K : Type} [Field K]

abbrev Cell (n p : ℕ) := Fin n × Fin p
abbrev Entries (n p : ℕ) (K : Type) := Cell n p → K

def col (a : Data n p m K) (i : Fin m) : Entries n p K :=
  fun z => entry a i z.1 z.2

def chosen (a : Data n p m K) (s : Support m) (i : Fin m) : Entries n p K :=
  if s i then col a i else 0

def space (a : Data n p m K) (s : Support m) : Submodule K (Entries n p K) :=
  span K (Set.range (chosen a s))

variable {a : Data n p m K} {b : Data n p d K} {s : Support m} {t : Support d}

theorem col_mem {i : Fin m} (h : s i = true) : col a i ∈ space a s := by
  apply subset_span
  exact ⟨i,by simp [chosen,h]⟩

theorem space_le {U : Submodule K (Entries n p K)}
    (h : ∀ i, s i = true → col a i ∈ U) : space a s ≤ U := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : s i = true
  · simpa [chosen,hi] using h i hi
  · simp [chosen,hi]

theorem write (h : space a s ≤ space b t) :
    ∃ c : Fin m → Fin d → K, ∀ i z, ∑ j, c i j * chosen b t j z = chosen a s i z := by
  have h' (i : Fin m) := (mem_span_range_iff_exists_fun K (v := chosen b t)).mp
    (h (subset_span (Set.mem_range_self (f := chosen a s) i)))
  choose c hc using h'
  exact ⟨c,fun i z => by simpa [Finset.sum_apply] using congrFun (hc i) z⟩

theorem form (a : Data n p m K) (s : Support m) (i : Fin n) (j : Fin p) :
    symbolic a s i j = C (a.1 i j) + ∑ l, X l * C (chosen a s l (i,j)) := by
  simp only [symbolic,Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases h : s k <;> simp [chosen,h,col]

theorem rank_le (h₀ : a.1 = b.1) (h : space a s ≤ space b t) :
    rank a s ≤ rank b t := by
  obtain ⟨c,hc⟩ := write h
  let f : Fin d → Pol m K := fun j => ∑ i, X i * C (c i j)
  let φ : Pol d K →+* Pol m K := eval₂Hom C f
  have he : (symbolic b t).map φ = symbolic a s := by
    ext u v : 1
    simp only [Matrix.map_apply,form,h₀,φ,map_add,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',f]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc i (u,v),map_sum,Finset.mul_sum]
    simp only [map_mul,mul_assoc]
  unfold rank
  rw [← he]
  exact fracRank_map_le _ _

theorem rank_eq (h₀ : a.1 = b.1) (h : space a s = space b t) :
    rank a s = rank b t := le_antisymm (rank_le h₀ h.le) (rank_le h₀.symm h.ge)

end Rank2.RightBasis
