import Rank2.Forest.ChargeSeen

/-! The terminal scan pays for a single complete decision.
On every continuing scan the common tariff is linear in the
number and total volume of the reported requests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}

variable {K : Type} [Field K] {Y : Memory m p}
    {o : Visit Y} {C : Mid m K} {R : EntryTable m p K} {a q : Probe p K}


def inquiryCoeff (f : Rates) := 12*inquiry f

theorem investigate (f : Rates) (j : Design m n p) (o : Visit Y) :
    Inspection.internal f j Y o ≤ inquiryCoeff f*loss f m*Tariffs.start m := by
  have hs := seen (o := o) (t := m) f j (fun _ _ => Charge.count_le _)
  refine hs.trans ((Nat.mul_le_mul_left _ (exhaustive j)).trans ?_)
  unfold inquiryCoeff
  ring_nf
  omega

theorem advancing (f : Rates) (ho : o.Valid j.single j.limit C R a q)
    (ha : o.Advance j.single j.gap) :
    Inspection.internal f j Y o ≤ inquiryCoeff f*loss f m*((j.gap+o.volume)*j.rate) := by
  cases hs : j.single with
  | false =>
    have hx := seen f j (o := o) (t := j.limit) (fun _ => in_range ho)
    have hm : width m*inspection j j.limit ≤ 6*((j.gap+o.volume)*j.rate) :=
      (medium j hs).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
    exact (hx.trans (Nat.mul_le_mul_left _ hm)).trans_eq (by unfold inquiryCoeff;ring)
  | true =>
    have hx := seen f j (o := o) (t := o.volume) (short ho ha hs)
    refine hx.trans ((Nat.mul_le_mul_left _ (ordered j hs o.valid_volume)).trans ?_)
    unfold inquiryCoeff
    ring_nf
    omega

end Rank2.Forest.Epoch.Finance

