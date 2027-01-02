import NR15.Descent.Pressure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}


namespace Segment
variable {s : Chain.Strip} (g : Segment x a a₀ i t s)
include g

theorem outside (e : j ∉ cell a i) : pressure x a₀ j ≤ pressure x a j := by
  obtain ⟨_,_,_,v,_⟩ := g.data
  unfold pressure
  by_cases h : active x a₀ j
  · have w : active x a j := by
      obtain ⟨r,l,u⟩ := h
      have m : j ∈ cell a r := v.order u
      exact ⟨r,v.earlier (fun t => e (by rw [← cell_same t];exact m)) l,m⟩
    rw [ite_eq_left h,ite_eq_left w]
    exact Mouth.monotone (fun _ r => v.order r)
  rw [ite_eq_right h]
  exact Nat.zero_le _

theorem inside (e : j ∈ cell a i) :
    dyadic (pressure x a₀ j) + 1 ≤ dyadic (pressure x a j) := by
  obtain ⟨_,_,_,v,_⟩ := g.data
  have f : active x a j := ⟨_,v.first.toHot,e⟩
  have b : x.scale.2.2 < Mouth.mass x.scale (cell a i) := v.first.high
  unfold pressure
  rw [ite_eq_left f,cell_same e]
  apply dyadic_drop (Nat.zero_lt_of_lt b)
  split
  next u =>
    obtain ⟨r,l,z⟩ := u
    rw [cell_same z]
    exact le_of_not_gt fun q => v.last.2.1 r
      ⟨l,(v.last.2.2 j r z).mp e,q⟩
  omega

theorem decay :
    credit x a₀ + Mouth.mass x.scale (cell a i) ≤ credit x a := by
  unfold credit Mouth.mass
  have h : (cell a i).toFinset = Finset.univ.filter (fun j => j ∈ cell a i) := by
    ext j
    simp
  rw [h,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  split
  next e =>
    simpa only [Nat.mul_add,Nat.mul_one] using
      Nat.mul_le_mul_left (Mouth.value x.scale j.val) (g.inside e)
  next e =>
    rw [add_zero]
    exact Nat.mul_le_mul_left _ (dyadic_mono (g.outside e))
end Segment


end NR15.Descent
