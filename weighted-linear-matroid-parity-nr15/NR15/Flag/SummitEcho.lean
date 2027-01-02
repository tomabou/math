import NR15.Flag.SummitWave

/-! Total charge for both directions of external probing,
directory indexing and final label recovery. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR15.Run NR15.Root
open scoped Classical
namespace Size
variable {f g u v : Fun} {a b : Size → ℕ}


theorem area (w : Bool) : Bud (fun x => Echo.area (x.N,x.R,w)) B := by
  cases w
  · have y := (baseN.plus (ten.lift DP)).plus (Bud.one.lift oneP)
    exact (((probeP.plus (Bud.one.lift oneD)).times y).lift fun x =>
      (mul_comm (D x) (P x)).le)
  have y := (baseR.plus ten).plus (Bud.one.lift oneD)
  exact (probeD.plus (Bud.one.lift oneP)).times y

theorem patch (w : Bool) :
    Bud (fun x => Patch.fee (1/4) (allowance x.N x.R w)
      (quota x.R) (Echo.D (x.N,x.R,w)) (quota x.R)) A := by
  cases w
  · exact (mainP.times ((probeP.plus ten).plus (Bud.one.lift oneD))).lift TD
  exact (mainD.times ((probeD.plus (ten.lift DP)).plus (Bud.one.lift oneP))).lift JP

theorem cascade (w : Bool) :
    Bud (fun x => Echo.price (1/4) (x.N,x.R,w) (Course.count x.N)) A := by
  have p := (wideN.times (ten.plus (Bud.one.lift oneD))).plus (area w)
  exact (levels.plus Bud.one).byL ((p.lift BA).plus (patch w))

theorem tax :
    Bud (fun x => Parcel.tax (1/4) x.N x.R (Course.count x.N)) A :=
  (cascade false).plus (cascade true)

theorem shipping :
    Bud (fun x => Parcel.dueCost (1/4) x.N x.R (Course.count x.N)) A := by
  have m := (baseN.sum (Bud.num 2 oneP)).withL (baseN.logs.plus Bud.one)
  have p := m.plus ((small 3).byL baseN)
  exact (((ten.plus (Bud.one.lift oneD)).times p).lift fun x =>
    (mul_comm (D x) (P x)).trans_le (BA x)).plus tax

theorem course : Bud (fun x => Course.price (1/4) x.N x.R x.m) A :=
  ((baseM.plus (Bud.one.lift oneP)).lift fun x => x.PB.trans x.BA).plus
    (levels.byL (shipping.maximum wave))

theorem vault : Bud (fun x => Vault.bill x.N x.R) A :=
  (wideN.times ((ten.plus traversal).plus (Bud.one.lift oneD))).lift BA

theorem amount : Bud (fun x => work (1/4) x.N x.R x.m) A :=
  course.plus ((tax.plus vault).plus ((small 2).byL ((wideN.times wideR).lift BA)))

end Size
end NR15.Flag.Ordered.Bottom.Pass.Summit
