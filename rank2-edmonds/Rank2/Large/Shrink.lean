import Rank2.Large.Order
import Rank2.Large.Source

/-! Selecting a basis in a short and wide panel. Running the dense
row-pivot loop on the transpose gives an ordered set of actual columns.
The cost is linear in the wide dimension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Run Code
variable {K I T U V : Type} [Field K] [DecidableEq K] [Fintype I] [Online.Address I] [Fintype T] [Online.Address T]
  [Fintype U] [Online.Address U] [Fintype V] [Online.Address V] {g : Gauge K} {b N n : ℕ} {A : Matrix I T K}

omit [DecidableEq K] [Fintype I] [Online.Address I] [Online.Address T] in
theorem space_all (A : Matrix I T K) : space A univ = A.mulVecLin.range := by
  simp [space,Matrix.range_mulVecLin]

omit [Fintype U] [Fintype V] [Online.Address I] [Online.Address T] in
theorem rectangular_tr (g : Gauge K) (A : Matrix I T K) :
    Reads g tr A Aᵀ (matCost (Fintype.card T) (Fintype.card I) 4) 0 := by
  have hp : Reads g Code.arg A A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact matrix_meets (M := Aᵀ) (f := fun i j => get .arg j i) (fun i j => get_meets j i hp)

omit [Online.Address I] [Online.Address T] [Online.Address U] [Online.Address V] in
theorem rectangular_take (g : Gauge K) (A : Matrix I T K) (f : U → I) (q : V → T) :
    Reads g (getRows f q) A (A.submatrix f q) (matCost (Fintype.card U) (Fintype.card V) 4) 0 := by
  have hp : Reads g Code.arg A A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact matrix_meets (M := A.submatrix f q) (f := fun i j => get .arg (f i) (q j))
    (fun i j => get_meets (f i) (q j) hp)

theorem matCost_mono {i j v u r s : ℕ} (hi : i ≤ u) (hj : j ≤ v) (hr : r ≤ s) :
    matCost i j r ≤ matCost u v s :=
  Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul hj (Nat.add_le_add_right hr _)) _)

namespace Dense
variable [DecidableEq T] [DecidableEq I]

def shrink : Flow (Mat I T) (Mat I T) (Finset T) :=
  (run univ (Online.ordered Finset.univ) ∅).runOn tr

def shrinkCost (n N : ℕ) := matCost N n 4 + n*cost N n

theorem shrink_ok (ha : Small g b A) (hi : Fintype.card I ≤ n)
    (ht : Fintype.card T ≤ N) (hn : n ≤ N) :
    ∃ D : Finset T, Fintype.card D ≤ Fintype.card I ∧
      (pick A D).mulVecLin.range = A.mulVecLin.range ∧
      Flow.Holds shrink (height g) A A D (shrinkCost n N) (peak N b) := by
  have hc : Chart (1 : Matrix T T K) ∅ (space Aᵀ ∅) := by
    simpa [space] using Chart.initial K T
  obtain ⟨D,P,_,_,hd,hr⟩ := run_ok ha.transpose ht (hi.trans hn) hc
    (Online.ordered (Finset.univ : Finset I)) (seen_all _)
  rw [Online.ordered_toFinset,empty_union,space_all] at hd
  rw [Online.length_ordered,card_univ,Matrix.one_mul] at hr
  refine ⟨D,?_,hd.seen.pick_range,(hr.runOn (rectangular_tr g A)).weaken ?_ (by omega)⟩
  · rw [Fintype.card_coe,← hd.dim]
    exact Matrix.rank_le_card_width _
  · exact Nat.add_le_add (matCost_mono ht hi le_rfl) (Nat.mul_le_mul hi
      (Nat.mul_le_mul ht (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)))

end Dense
end Rank2.Large
