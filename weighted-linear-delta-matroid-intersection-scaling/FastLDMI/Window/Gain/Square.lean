import FastLDMI.Window.Gain.Split

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Motion Conform
noncomputable section
namespace Gain
open Tier.Sectional (Closed Merges)
open Crown
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C F G E J T H U : Finset V} {m σ : V → V}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {L : Polar.Change V K}
  {x y z w : Store V K} {v : Axis V} {n b e d : ℕ}
  {D : Motion.Decision V K} {order : List V} {κ : ℕ}

theorem pairs_area (C : Finset V) (m : V → V) :
    Hunt.Code.pairs m C + area C m = C.card*C.card := by
  unfold Hunt.Code.pairs area
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ C, C.card := ?_
    _ = _ := by rw [sum_const,smul_eq_mul]
  refine sum_congr rfl fun i v => ?_
  rw [show (part C m i).card = ∑ j ∈ C, if m i = m j then 1 else 0 by
    simp [part,eq_comm]]
  rw [← sum_add_distrib,card_eq_sum_ones]
  exact sum_congr rfl fun j w => by by_cases p : m i = m j <;> simp [p]

theorem Region.area (a : Region E m σ) :
    (∑ h ∈ roots E m, Hunt.Code.pairs σ (family m h)) + Crown.area E σ = Crown.area E m := by
  have t : (∑ h ∈ roots E m, Crown.area (family m h) σ) = Crown.area E σ :=
    a.breakdown id
  rw [← t,← sum_add_distrib]
  exact (sum_congr rfl fun h _ => pairs_area (family m h) σ).trans (a.consolidated id)

theorem Splits.area_cost (a : Splits E m σ H) :
    (∑ h ∈ H, Hunt.Code.pairs σ (family m h)) + Crown.area E σ ≤ Crown.area E m := by
  rw [← a.toRegion.area]
  exact Nat.add_le_add_right (sum_le_sum_of_subset a.roots) _

theorem Region.light_gain (a : Region E m σ)
    (b : V → ℕ)
    (p : ∀ h ∈ roots E m, Crown.light (family m h) σ + b h ≤
      (family m h).card * Nat.log 2 (family m h).card) :
    Crown.light E σ + (∑ h ∈ roots E m, b h) ≤ Crown.light E m := by
  have t : (∑ h ∈ roots E m, Crown.light (family m h) σ) = Crown.light E σ :=
    a.breakdown (Nat.log 2)
  have e : (∑ h ∈ roots E m, (family m h).card * Nat.log 2 (family m h).card) =
      Crown.light E m := a.consolidated (Nat.log 2)
  rw [← t,← e,← sum_add_distrib]
  exact sum_le_sum p

end Gain

end
end FastLDMI.Gliding
