import NR53.Prices

/-! Prepay the unchanged live vertices before advancing the common clock. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset
variable {d m h : ℕ} {F : Type} [Field F]
  {A : Mat F d m} {costs : Fin m → ℤ} {L L' : Prices d h}
  {J : Selection m} {S Z : Selection d}

def lowerIdle (L : Prices d h) (S Z : Selection d) (t : ℕ) : Prices d h :=
  { L with price := fun j => if j ∈ S ∧ j ∉ Z then L.price j - (t:ℤ) else L.price j }

theorem lowerIdle_feasible (q : Feasible A costs L J S) (Z : Selection d) (t : ℕ) :
    Feasible A costs (lowerIdle L S Z t) J S := by
  refine ⟨q.basis,q.odd,?_⟩
  intro K T sub basis
  have u := q.lower K T sub basis
  rw [slack_formula sub] at u ⊢
  refine u.trans (sub_le_sub_left ?_ _)
  apply Finset.sum_le_sum
  intro i _
  simp only [lowerIdle]
  split <;> omega

theorem lowerIdle_plus (S : Selection d) (Z : Selection d) (t : ℕ)
    (step : ∀ i : ↥S, L'.price i.val = L.price i.val + if i.val ∈ Z then (t:ℤ) else 0) :
    ∀ i : ↥S, L'.price i.val = (lowerIdle L S Z t).price i.val + (t:ℤ) := by
  intro i
  rw [step i]
  by_cases v : i.val ∈ Z <;> simp [lowerIdle,i.property,v]

end NR53.Branched.Rescan.Period
