import FastLDMI.Audit.Mass.Clock
import FastLDMI.Audit.Mass.Bits
import FastLDMI.Audit.Mass.Deliver
import FastLDMI.Audit.Price.Public

/-! # A bound independent of the measured displacement -/

open LDMI
namespace FastLDMI.Audit.Mass
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 420000

variable {K : Type} [Field K] [DecidableEq K] {n x y W d T : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Price.Core n x y K}
open Global.Concrete
variable {f : Forest (Price.seat n x y q)} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : List (Page q)}
    {v : Vouchers} {k : Global.Prices}

theorem belongs (bank : Global.Covered q v k) (ok : Price.Appropriate n x y q)
    (h : IsSkew J) (inner : Price.Inner J s f l) :
    ∀ j ∈ l, Stamped v j := by
  obtain ⟨_,rate⟩ := ok.rating
  let t := Logger.room (labels n x y)
  have room : 2 * labels n x y + 2 ≤ rows (labels n x y) := le_rfl
  obtain ⟨_,c,e,z,_⟩ := History.skew bank t room (by decide : 64 ≤ 256)
    (by decide) ok.dimension rate h
  obtain ⟨c',e',b,log,_,_,r,_⟩ := inner
  have eq : c' = c := funext fun i => Int.cast_injective ((e' i).symm.trans (e i))
  subst c'
  apply stamps bank room rate z.alternating ⟨_,z.all⟩ z.zeroBlock (W:=maxWeight J) _ r
  intro i
  exact (z.bounded i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by
    rw [ok.dimension]
    exact Nat.le_mul_of_pos_left _ (by decide))) _)

theorem variation_bound (bank : Installed q v k) (u₀ : Four q v) (ok : Price.Appropriate n x y q)
    (h : IsSkew J) (safe : Price.Safe J s f) (t : CallTree.total f ≤ T) :
    let d := (256*421)*inputSize n x y
    diameter d (maxWeight J) (Price.distance f) < 2^width d (maxWeight J) T := by
  obtain ⟨size,_,_,⟨inner,eq,u⟩,_⟩ := safe
  rw [u]
  exact Mass.range (accumulated bank u₀ size inner.project.1
    (belongs bank.covered ok h inner) ((clock eq).trans t))


end
end FastLDMI.Audit.Mass
