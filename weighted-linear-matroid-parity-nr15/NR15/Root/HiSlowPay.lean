import NR15.Root.HiPackage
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


theorem span_bound (t : Stage F) (h : 5 ≤ l) : span t ≤ Epoch.factor l (total (size t)) :=
  (logFactor_mono (widens t)).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
    (fee_floor h))

theorem sweep_cost (v : Renew.Allowed t x x.1.1) (d : 0 < δ)
    (s : Renew.Small x (200*Study.span t)) (h : 6 ≤ l) :
    Renew.time δ t x ≤ Epoch.reserve δ l (size t) := by
  have a := Study.radius_bound t
  have r := v.rate a.1 a.2.2 s (Nat.le_mul_of_pos_left _ (h₀_pos t)) d
  exact (r.trans (Station.bill_le d)).trans ((action_cost t d.le h (h₀ t)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (small_h t))
      (zero_le_one.trans ((sized t).ample d.le l))))

local notation "A" => (fun i => Epoch.reserve δ l (size (T i)))
theorem slow_pay (d : 0 < δ) (z : 5000 ≤ l)
    (q : ∀ i, Renew.Small (Y i) (200*Study.span (T i)))
    (y : Paced F X (fun i => Digit.bare (Y i)) A L) :
    Paced F X (fun i => ((r i).body (Station.gridAt (T i) (Y i)).1).code) A L := by
  have b : Budget A := fun i => ((sized _).ample d.le l).trans ((sized _).budget d.le l)
  have g := Paid.input (F:=F) (a:=X) («T»:=A)
  have u := (g.snd.fst.snd.fst.fst).paced L
  have o := ((u.pair y).pair y.fst.fst).seq
    (((Renew.paid_turn d (fun i => (r i).legal)).mono (U:=A) (fun i =>
      sweep_cost (r i).legal d (q i) (by omega : 6 ≤ l))).cap
      (fun i => ((r i).legal.lag_le (Study.radius_bound _).1 (Study.radius_bound _).2.2).trans
        (span_bound _ (by omega : 5 ≤ l))))
  exact repack r b o.fst o.snd.fst o.snd.snd

end Glide
end NR15.Root.High
