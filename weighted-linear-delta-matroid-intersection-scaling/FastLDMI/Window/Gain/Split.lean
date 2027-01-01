import FastLDMI.Window.Gain.Fibres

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

structure Splits (E : Finset V) (m σ : V → V) (H : Finset V) : Prop extends Region E m σ where
  roots : H ⊆ Gain.roots E m
  splits : ∀ h ∈ H, 2 ≤ sites (family m h) σ

def bill (E : Finset V) (m σ : V → V) := Crown.spare E m - Crown.spare E σ

namespace Splits
variable (a : Splits E m σ H)
include a

theorem count : sites E m + H.card ≤ sites E σ := by
  have s : sites E m = (Gain.roots E m).card := sites_eq _ _
  rw [s,← a.whole,show H.card = ∑ h ∈ Gain.roots E m, if h ∈ H then 1 else 0 by
    simp [inter_eq_right.mpr a.roots]]
  rw [card_eq_sum_ones,← sum_add_distrib]
  refine sum_le_sum fun h t => ?_
  split
  · exact a.splits _ (by assumption)
  rw [add_zero]; exact a.exists_child t

theorem enough : Crown.spare E σ + H.card ≤ Crown.spare E m := by
  have := a.count
  have := Crown.total E m
  have := Crown.total E σ
  omega

theorem cost : H.card ≤ bill E m σ := by
  have := a.enough
  unfold bill; omega

theorem used : (E.filter fun i => σ i = i ∧ m i ∈ H).card ≤ 2*bill E m σ := by
  have s : sites E m = (Gain.roots E m).card := sites_eq _ _
  have y : (E.filter fun i => σ i = i ∧ m i ∈ H).card + 2 * sites E m ≤ 2 * sites E σ := by
    rw [s,← a.whole,← a.touched H,card_eq_sum_ones,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun h t => ?_
    split
    · have := a.splits h (by assumption)
      omega
    have := a.exists_child t
    omega
  have := Crown.total E m
  have := Crown.total E σ
  unfold bill; omega

end Splits

end Gain

end
end FastLDMI.Gliding
