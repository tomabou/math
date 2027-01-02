import NR15.Root.HiPackage
import NR15.Root.HiMixCost
import NR15.Root.HiPress
import NR15.Root.HiRate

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

variable (B : I → Body F) (Y : I → Digit.Frame F) (W₀ : I → Grid F)
  (r : ∀ i, Resting (B i).t (Y i) (B i).j)
local notation "T" => (fun i => Body.t (B i))
local notation "X" => (fun i => Body.code (B i))
local notation "R" => (fun i => Epoch.rate δ l (size (T i)))
local notation "L" => (fun i => Epoch.factor l (total (size (T i))))


theorem fast_pay (d : 0 < δ) (z : 5000 ≤ l)
    (q : ∀ i, Press.Ready δ (T i) (Y i) (Y i).1.1
      (batch (T i)) (batch (T i)) (buffer (T i)) (depth (T i)))
    (y : Paid F X (fun i => (Digit.bare (Y i),W₀ i)) R) :
    Paced F X (fun i => (((r i).body (patch (T i) (Y i) (W₀ i))).code,mix (Y i))) R L := by
  have b : Budget R := fun i => (sized _).ample d.le l
  have g := Paid.input (F:=F) (a:=X) («T»:=R)
  have task := g.snd.fst.snd.fst.fst
  have w := (((task.pair y.fst).pair y.fst.fst.fst).pair y.snd).paced L
  have o := w.seq (((pay_stack d q W₀).mono
    (fun i => clean_cost (T i) d.le z)).cap
      (fun i => (log_buffer (T i)).trans (fee_floor (by omega : 5 ≤ l))))
  exact (repack r b o.fst.fst.fst o.fst.snd o.fst.fst.snd).pair o.snd

end Glide
end NR15.Root.High
