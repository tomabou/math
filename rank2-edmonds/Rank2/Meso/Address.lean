import Rank2.Meso.Wanted
import Rank2.Large.Ordinal

/-! A scan matches incoming and surviving labels to their actual source
columns once per refresh. The comparison uses only the numbering of
the ambient input coordinates, independent of both cache states. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Code Run Finset Large Flow

variable {J K : Type} [Fintype J] [DecidableEq J]
  [Field K] [DecidableEq K] {W : Wire} {x : W K} {h : K → ℕ}
  {e f s : Finset J} {w : ℕ}

abbrev Source (e s : Finset J) := Option (↥e ⊕ ↥s)

def resolve (e s : Finset J) (old : Code W (Table J Flag)) (j : J) :
    Flow W W (Source e s) :=
  Flow.test (.atIdx old j)
    ((findLabel j e).map (Option.map Sum.inl))
    ((findLabel j s).map (Option.map Sum.inr))

def registry (e f s : Finset J) (old : Code W (Table J Flag)) :
    Flow W W (↥f → Source e s) :=
  every (fun j => resolve e s old j.val) (fun _ => none)

def origin (e f : Finset J) (j : f) : Source e (f \ e) :=
  if hj : j.val ∈ e then some (.inl ⟨j.val,hj⟩)
  else some (.inr ⟨j.val,mem_sdiff.mpr ⟨j.property,hj⟩⟩)

theorem resolve_ok {old : Code W (Table J Flag)}
    (ho : Meets (old.run h x) (PutMask.bits e) 0 0) (j : f) :
    Holds (resolve e (f \ e) old j.val) h x x (origin e f j) (3+Fintype.card J*9) 0 := by
  have hh := PutMask.read_ok ho j.val
  by_cases hj : j.val ∈ e
  · rw [origin,dite_eq_left hj]
    exact test_yes (hh.yes hj)
      ((findLabel_ok e _ hj h x).map (Option.map Sum.inl))
  · rw [origin,dite_eq_right hj]
    exact test_no (hh.no hj)
      ((findLabel_ok (f \ e) _ (mem_sdiff.mpr ⟨j.property,hj⟩) h x).map (Option.map Sum.inr))

theorem registry_ok {old : Code W (Table J Flag)}
    (ho : Meets (old.run h x) (PutMask.bits e) 0 0) (hj : Fintype.card J ≤ w)
    (hf : Fintype.card J * f.card ≤ w) :
    Holds (registry e f (f \ e) old) h x x (origin e f) (13*w) 0 := by
  obtain ⟨z,hz,hm⟩ := every_spec (P := fun j t => t = origin e f j)
    (fun j => ⟨_,rfl,resolve_ok ho j⟩) (fun _ => none)
  rw [funext hz,Fintype.card_coe] at hm
  rw [Nat.mul_comm] at hf
  have hu := card_le_univ f
  exact hm.weaken (by rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc]; omega) le_rfl

end Rank2.Meso.Cache
