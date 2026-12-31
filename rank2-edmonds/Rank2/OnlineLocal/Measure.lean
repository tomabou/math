import Rank2.OnlineLocal.ScreenGuard
import Rank2.OnlineLocal.Exclude
import Rank2.OnlineLocal.StockReply
import Rank2.OnlineLocal.LensPoint
import Rank2.Internal.PermitAsk

/-! Measure with an empty local forest, then screen the returned
root labels against the archived comparison index. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.LensRun
open Online Local Local.Lens UniformForest Forest
variable {m q d c b t a : ℕ} {p : Exclude m}

def meterFee (m q c : ℕ) := fee m q+16+c

def measureAt (e : Runner d q 1 c b) (s : Seats m q) (z : Selector m) :
    FF' (measure s.spec z.spec e.routine.spec) Routing.spec (meterFee m q c) (b+36) := by
  unfold Lens.measure
  rw [←Archive.model_empty]
  let w := (gatherAt s z d).mono (d:=meterFee m q c) (by unfold meterFee;omega) le_rfl
  let r := (e.solve (Archive.empty q 1)).mono (c':=meterFee m q c) (by unfold meterFee;omega) le_rfl
  let v := FF'.after w r
  exact (v.bind (next:=Routing.spec) (b':=2)
    (q:=fun i => Flow.send (V:=fun _ : Route q => Flat.Weights q) i.2 .snd)
    (fun u => FF'.send (V:=fun _ : Route q => Flat.Weights q) (view:=Routing.spec) u.2 EC.snd)).pad (b:=b+36) (by omega)

def questionFee (m q c t a : ℕ) := meterFee m q c + scanCost m q t a

@[macro_inline] def askAt (e : Runner d q 1 c b) (s : Seats m q) (z : Selector m)
    (f : ∀ i, EC (p i) t a) :
    FF' (askPaid s.spec z.spec e.routine.spec p) id (questionFee m q c t a) (b+3*toll m+76) := by
  let u := (measureAt e s z).mono (c':=questionFee m q c t a)
    (by unfold questionFee;omega) le_rfl
  let h (R : Routing q) := (screenAt s R f).mono (d:=questionFee m q c t a)
    (by unfold questionFee;omega) le_rfl
  unfold askPaid inspect
  refine (FF'.bind (next:=id) (b':=3*toll m+28) (FF'.after EC.fst u).retain
    (q:=fun C => takeFlow ((screening s.spec C p).withData (Lens.read d m q (Lens.Box m))
      (fun _ => .seq .fst .fst))) (fun R => ?_)).pad (b:=b+3*toll m+76) (by omega)
  exact ((h R).around (g:=fun _ => .seq .fst .fst) (EC.pair .snd (.seq .fst .snd))
    (fun _ => EC.seq .fst .fst)).forest.pad (by omega)

end Rank2.OnlineLocal.LensRun
