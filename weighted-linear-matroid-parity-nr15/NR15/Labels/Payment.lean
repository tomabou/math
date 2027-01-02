import NR15.Labels.Lists
import NR53.Observe
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Labels

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]

theorem changed (k : Fin p) (e : k ∈ J ∆ K) :
    pairFee K (markedCost c K) k = -pairFee J (markedCost c J) k + 8 := by
  rcases mem_symmDiff.mp e with ⟨z,h⟩ | ⟨z,h⟩ <;>
    simp [pairFee,markedCost,workCost,mark,z,h] <;> ring

theorem step_cost (r : T ⊆ S) (g : Rates (a.restrict r) K (markedCost c K) L π)
    (e : X.Perm (a.order (J ∆ K))) :
    weight π X = - 2*(NR53.cost (markedCost c J) K - NR53.cost (markedCost c J) J) +
      8*((J ∆ K).card:ℤ) := by
  have z : X.Perm ((a.restrict r).order (J ∆ K)) := e
  rw [value g z,sum_congr rfl (fun i h => changed (c:=c) i h),
    sum_add_distrib,sum_neg_distrib,fee_sum,symmDiff_symmDiff_cancel_left,sum_const,nsmul_eq_mul]
  ring

theorem exact_payment (t : Tight A (markedCost c J) L J S K T)
    (g : Rates (a.restrict t.sub) K (markedCost c K) L π)
    (e : X.Perm (a.order (J ∆ K)))
    (z : weight q (a.cuts T) = 2*NR53.cost L.price (S \ T)) :
    5*(weight π X + weight q (a.cuts T)) + Height.excess X + 8 ≤
      56*((J ∆ K).card:ℤ)+8 := by
  have f := t.exactCost
  rw [slack_formula t.sub] at f
  rw [step_cost t.sub g e,z,Height.excess,e.length_eq,size]
  omega


end NR15.Labels
