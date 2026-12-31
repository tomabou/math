import Rank2.Large.Order

/-! Dense membership masks for two sparse panel operations. A pass over
the full ambient index set is already allowed for each step. The bounds
include converting a selected-address table back to original names. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.PivotLocal.ThinOut
open Online (Address ordered mem_ordered length_ordered)
open Large Code Run Finset Flow PutMask
variable {I K : Type} [Fintype I] [Address I] [DecidableEq I] [Field K] [DecidableEq K]
  {W : Wire} {S : Finset I}

def gather (l : List I) : Flow W W (Finset I) :=
  (extractSet .arg).runOn (writeAll l)

theorem gather_ok (h : K → ℕ) (x : W K) (l : List I) :
    Holds (gather l) h x x l.toFinset (Fintype.card I*7 + l.length*3) 0 := by
  have hm : Meets ((Code.arg : Code (PutMask.Map I) _).run h (PutMask.bits l.toFinset))
      (PutMask.bits l.toFinset) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ((extractSet_ok hm).runOn (writeAll_ok l h x)).weaken (by omega) le_rfl

def original (T : Finset S) : Flow W W (Finset I) :=
  gather ((ordered T).map Subtype.val)

theorem original_ok (h : K → ℕ) (x : W K) (T : Finset S) :
    Holds (original T) h x x (T.image ((↑) : S → I)) (Fintype.card I*10) 0 := by
  have he : ((ordered T).map Subtype.val).toFinset = T.image ((↑) : S → I) := by
    ext; simp
  have hm := gather_ok h x ((ordered T).map Subtype.val)
  rw [he,List.length_map,length_ordered] at hm
  have ht := card_le_univ T
  rw [Fintype.card_coe] at ht
  exact hm.weaken (by have := card_le_univ S;omega) le_rfl

def combine (S T : Finset I) : Flow W W (Finset I) :=
  gather (ordered S ++ ordered T)

theorem combine_ok (h : K → ℕ) (x : W K) (S T : Finset I) :
    Holds (combine S T) h x x (S ∪ T) (Fintype.card I*13) 0 := by
  have he : (ordered S ++ ordered T).toFinset = S ∪ T := by ext; simp
  have hm := gather_ok h x (ordered S ++ ordered T)
  rw [he,List.length_append,length_ordered,length_ordered] at hm
  exact hm.weaken (by have := card_le_univ S;have := card_le_univ T;omega) le_rfl

end Rank2.PivotLocal.ThinOut
