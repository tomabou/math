import WLMI.ColorHeight.EnvelopeRapid
import WLMI.ColorHeight.EnvelopeSpine
import WLMI.ColorHeight.ClockAll
import WLMI.ThreadBits.SurveyLevel

/-! # Combining the clocks, the internal operations and the guarded price of a digit -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Flag.Tiers
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem partCap : Cap fun x => LongRun.portalBill x.C x.n x.r x.i x.b := by
  clock_bound

def innerBill (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (x : Sample) :=
  max (max (Normal.fee x.C S x.n) (rapidBill x.C M x.n x.b))
    (max (Warm.preparation x.C F x.n x.r x.i x.b)
      (max (spineBill x.C Z x.n x.r x.i x.b) (LongRun.portalBill x.C x.n x.r x.i x.b)))

theorem innerCap (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) :
    Cap (innerBill F Z M S) :=
  ((normalCap S).sup (rapidCap M)).sup ((preparationCap F).sup ((spineCap Z).sup partCap))

def timeBill (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (x : Sample) :=
  max (Normal.bill M S x.n (samples x.L) (digits x.L))
    (max (span x.n (Warm.bill F Z x.n x.r (samples x.L)) (digits x.L))
      (RealTime.priceBill (LongRun.bill F x.n x.r (samples x.L)) (digits x.L)))

theorem timeCap (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) :
    Cap (timeBill F Z M S) :=
  (denseClock M S).sup ((warmClock F Z).sup (farClock F))

theorem chargePoly (S : MM.Square) {f : ℕ → ℕ} (hf : Poly f) :
    Poly (fun i => GateBits.fee S (2*i) i (f i)) :=
  (Poly.const (GateBits.scale S)).mul
    (((((Poly.const 1).add ((Poly.const 2).mul Poly.id)).add Poly.id).add hf).pow 8)

theorem pacePoly (S : MM.Square) : Poly (fun i => Model.pace (Scalar.rate S i)) :=
  (Poly.const 20).mul ((((Poly.const (Scalar.price S)).mul
    ((Poly.id.add (Poly.const 1)).pow 7)).add (Poly.const 1)).pow 2)

def basic (F : Sharp) (i : ℕ) :=
  max i (max (digits i) (max (Fitting.fee i) (max (Scanning.fee F i)
    (max (Transfer.densePrice (a:=1000) (d:=251) F i)
      (Transfer.widePrice (a:=1000) (d:=251) F i)))))

theorem basic_poly (F : Sharp) : Poly (basic F) := by
  have a : Poly digits := by unfold digits stride; poly_bound
  exact Poly.id.sup (a.sup (Fitting.fee_poly.sup ((Scanning.fee_poly F).sup
    ((Transfer.dense_poly (a:=1000) (d:=251) F).sup (Transfer.wide_poly (a:=1000) (d:=251) F)))))

def charged (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (i k : ℕ) :=
  max (basic F i) (max k (cost (GateBits.fee S (2*i) i k) (Model.pace (Scalar.rate S i))
    ((timeCap F Z M S).upper i)))

theorem charged_poly (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square)
    {f : ℕ → ℕ} (hf : Poly f) : Poly fun i => charged F Z M S i (f i) :=
  (basic_poly F).sup (hf.sup ((chargePoly S hf).add
    (((pacePoly S).mul (timeCap F Z M S).poly).mul ((chargePoly S hf).add (Poly.const 2)))))

end WLMI.ThreadBits.Digits
