import NR15.Flag.SummitFees

/-! A chronological pass charges both colour directions, one
long dimension and one short dimension in each case. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR15.Run NR15.Root
open scoped Classical
namespace Size
variable {f g u v : Fun} {a b : Size → ℕ}


theorem wideN : Bud (fun x => (x.N:ℝ)+1) P := baseN.plus (Bud.one.lift oneP)
theorem wideR : Bud (fun x => (x.R:ℝ)+1) D := baseR.plus (Bud.one.lift oneD)

theorem affine :
    Bud (fun x => Wave.linear (1/4) x.N x.R (quota x.R) x.R x.N) A := by
  have a := (small 2).byL ten
  have b := (small 2).byL baseN
  have e := (b.times ten).plus (((wideN.times (baseR.plus a)).plus
    ((baseN.plus (a.lift DP)).times wideR)).withL scaled)
  have p := e.plus (((baseN.times ten).plus (b.lift PB)).plus (baseN.times wideR))
  have q := (mainS.times (((small 3).byL baseN).plus (a.lift DP))).lift JP
  exact (p.lift BA).plus q

theorem slots : Bud (fun x => Wave.paidSlots (1/4) x.N x.R) A :=
  (affine.plus ((mainP.times (probeP.plus ten)).lift TD)).plus
    ((mainD.times (probeD.plus (ten.lift DP))).lift JP)

theorem overhead : Bud (fun x => Wave.overhead (1/4) x.N x.R) T :=
  ((mainP.plus ((probeP.lift DP).lift PT)).plus
    ((mainD.lift JT).plus (probeD.lift PT))).plus
    ((((small 3).byL baseN).plus (Bud.one.lift oneP)).lift PT)

theorem billed : Bud (fun x => Wave.bill (1/4) x.N x.R) A := by
  have q := ((ten.lift DP).logs.plus (small 2)).byL slots
  have v := (small 4).byL (ten.plus ((small 2).lift oneD))
  exact q.plus ((v.times overhead).lift fun x =>
    (mul_comm (D x) (T x)).trans_le (TD x))

theorem wave : Bud (fun x => Wave.payment (1/4) x.N x.R) A :=
  (((ten.lift DP).logs).lift oneA).maximum billed

end Size
end NR15.Flag.Ordered.Bottom.Pass.Summit
