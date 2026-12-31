import Rank2.Forest.CapList

/-! Interpreting the resulting duplicate-free list as a support. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace CapList
variable {I K : Type} [Fintype I] {A : Wire}

def flagged (e : I → Bool) := Finset.univ.filter fun i => e i

def picked (e : I → Bool) (k : ℕ) := (Finset.univ.toList.filter e).take k

def chosen (e : I → Bool) (k : ℕ) := (picked e k).toFinset

theorem distinct (e : I → Bool) (k : ℕ) : (picked e k).Nodup :=
  (Finset.univ.nodup_toList.filter e).take

theorem flagged_size (e : I → Bool) :
    (flagged e).card = (Finset.univ.toList.filter e).length := by
  have h : flagged e = (Finset.univ.toList.filter e).toFinset := by
    ext i
    simp [flagged]
  rw [h,List.toFinset_card_of_nodup (Finset.univ.nodup_toList.filter e)]

theorem chosen_size (e : I → Bool) (k : ℕ) :
    (chosen e k).card = min k (flagged e).card := by
  rw [chosen,List.toFinset_card_of_nodup (distinct e k),picked,List.length_take,flagged_size]

theorem chosen_sub (e : I → Bool) (k : ℕ) : chosen e k ⊆ flagged e := by
  intro i hi
  have h := List.mem_of_mem_take (List.mem_toFinset.mp hi)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(List.mem_filter.mp h).2⟩

theorem chosen_all {e : I → Bool} {k : ℕ} (hk : (flagged e).card ≤ k) :
    chosen e k = flagged e :=
  Finset.eq_of_subset_of_card_le (chosen_sub e k) (by rw [chosen_size,min_eq_right hk])

def run (e : I → Bool) (k : ℕ) : Select A (Finset I × Bool) :=
  (scan e Finset.univ.toList k).bind fun a => .label (a.1.toFinset,a.2)

theorem run_ok [Field K] [DecidableEq K]
    (g : Gauge K) (x : A K) (e : I → Bool) (k : ℕ) :
    Selects g (run e k) x
      (fun a => a = (chosen e k,decide (k ≤ (flagged e).card)))
      (8*Fintype.card I+4) 0 := by
  have h := scanned g x e Finset.univ.toList k
  rw [Finset.length_toList,Finset.card_univ] at h
  refine h.map ?_
  rintro _ rfl
  rw [flagged_size]
  rfl

end CapList
end Rank2.Forest
