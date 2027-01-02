import NR15.Root.HiQuickPay
import NR15.Root.HiCapsule
import NR15.Root.HiMixCost
import NR15.Root.HiPress
import NR15.Root.HiRate
import NR15.Root.HiSignalCost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable {I : Type*} {l k : ℕ}

variable (U : I → Signal F c)
local notation "X" => (fun i => Body.code (Signal.v (U i)))
local notation "T" => (fun i => Signal.t (U i))
local notation "M" => (fun i => Signal.x (U i))
local notation "V" => (fun i => Signal.pair (U i))
local notation "P" => (fun i => scale (T i) (M i) (Body.j (Signal.v (U i))))
local notation "B" => (fun i => Epoch.rate δ l (size (T i)))
local notation "Q" => (fun i => Epoch.factor l (total (size (T i))))
variable (d : 0 < δ) (a : 4194304 ≤ c) (z : 5000 ≤ l)

include d a z

set_option maxHeartbeats 350000 in
theorem swift (e : ∀ i, quick (T i) (M i) = true) :
    ∃ w : I → Body F, ∃ m : I → Courier.Mix F, (∀ i, Compatible (U i) (w i) (m i)) ∧
      Paced F X (fun i => ((w i).code,m i)) B Q := by
  have b : Budget B := fun i => (sized _).ample d.le l
  obtain ⟨S,W,f,p⟩ := brief T M V P d (fun i => (U i).board) e
  let Y := fun i => result (T i) (M i) (S i) (P i)
  have r : ∀ i, Resting (T i) (Y i) (U i).v.j := fun i => ((U i).march.progress (f i)).2.1
  refine ⟨fun i => (r i).body (patch (T i) (Y i) (W i)),fun i => mix (Y i),
    fun i => regular (U i) a (e i) (f i),?_⟩
  have q := fun i => (r i).press d ((U i).march.light (U i).fresh) (f i).grid
  have h := pay_setup (l:=l) U d.le
  have y := h.seq (p.mono (fun i => by
    simpa only [Nat.cast_one,mul_one] using action_cost (T i) d.le (by omega : 6 ≤ l) 1))
  exact fast_pay (fun i => (U i).v) Y W r d z q y

end Glide
end NR15.Root.High
