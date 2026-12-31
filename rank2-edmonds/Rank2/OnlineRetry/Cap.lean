import Rank2.Forest.CapFlags
import Rank2.Online.Address

/-! Take the first k successful labels in increasing order of their addresses. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace SortedCap
open CapList Online
variable {I K : Type} [Fintype I] [Address I] {A : Wire}

def picked (e : I → Bool) (k : ℕ) := ((ordered (Finset.univ : Finset I)).filter e).take k

def chosen (e : I → Bool) (k : ℕ) := (picked e k).toFinset

theorem distinct (e : I → Bool) (k : ℕ) : (picked e k).Nodup :=
  ((nodup_ordered Finset.univ).filter e).take

theorem flagged_size (e : I → Bool) :
    (flagged e).card = ((ordered (Finset.univ : Finset I)).filter e).length := by
  have h : flagged e = ((ordered (Finset.univ : Finset I)).filter e).toFinset := by
    ext i
    simp [flagged]
  rw [h,List.toFinset_card_of_nodup ((nodup_ordered Finset.univ).filter e)]

theorem chosen_size (e : I → Bool) (k : ℕ) :
    (chosen e k).card = min k (flagged e).card := by
  rw [chosen,List.toFinset_card_of_nodup (distinct e k),picked,List.length_take,flagged_size]

theorem chosen_sub (e : I → Bool) (k : ℕ) : chosen e k ⊆ flagged e := by
  intro i hi
  have h := List.mem_of_mem_take (List.mem_toFinset.mp hi)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(List.mem_filter.mp h).2⟩

def run (e : I → Bool) (k : ℕ) : Select A (Finset I × Bool) :=
  (scan e (ordered (Finset.univ : Finset I)) k).bind fun a => .label (a.1.toFinset,a.2)

theorem run_ok [Field K] [DecidableEq K]
    (g : Gauge K) (x : A K) (e : I → Bool) (k : ℕ) :
    Selects g (run e k) x
      (fun a => a = (chosen e k,decide (k ≤ (flagged e).card)))
      (8*Fintype.card I+4) 0 := by
  have h := scanned g x e (ordered (Finset.univ : Finset I)) k
  rw [length_ordered,Finset.card_univ] at h
  refine h.map ?_
  rintro _ rfl
  rw [flagged_size]
  rfl

end SortedCap
end Rank2.Forest

