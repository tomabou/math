import NR15.Tier.UaFrame
import NR15.Tier.TzDeliver
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Glaze
open NR15.Chamber
open NR53 Front Phys Wedge Wedge.Spin Matrix Finset Classical
open NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Repair NR53.Repair.Actual
variable {F : Type} [Field F] {n a : ℕ} [DecidableEq F]
  {i j : Fin n} {k q : ℕ} {u v : Pile F} {z y : Cabinet F}
  {h : Fin n → Pile F} {p π s : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {d : Plate F n} {L : Set (Fin n)}
set_option maxHeartbeats 850000

open Branched Branched.Refill Dual 
variable {X Y : Type} [Fintype X] {τ : Reprice.Task X n}
 {r : Route F n Y} {o l : ℕ} {color : Fin n → Bool}
 {κ : Replace.Packet F} {G : Matrix (Fin n) (Fin n) F}
 [NeZero n]

theorem uniform (b : Laid τ r o l i a color κ π p G z) :
    Uniform n a (conclude z) := by
  unfold Laid at b
  obtain ⟨_,_,fU,fH,B,A,P,M,e,_⟩ := b.ready
  apply walk (Front.walk e.ready)
  · change Uniform n a (Uncut.thin z)
    rw [b.run.input]
    let t := emptyPage n a (stamp τ) (padAxes π 0) κ
    refine ⟨sized t,fun j h => ?_⟩
    change (t.towers j).1 = 0 ∧ (t.towers j).2.1 = 0
    rw [Refill.File.towers,tab_out _ _ (show t.width ≤ j from h)]
    exact ⟨rfl,rfl⟩
  change (Uncut.thin z).1.1.1.1.1 = _
  rw [b.run.input]
  rfl

end NR15.Small.Screen.Glaze
