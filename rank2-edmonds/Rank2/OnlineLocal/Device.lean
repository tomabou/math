import Rank2.OnlineLocal.Choice
import Rank2.OnlineLocal.Measure
import Rank2.OnlineLocal.LensCheck
import Rank2.ExpandPass.Questions

/-! Package the three incoming uniform solvers. A common bound
on the two large routines simplifies bookkeeping for the pass. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.Round Forest
variable {m q d k c a b : ℕ}

structure Device (d m k c b : ℕ) where
  read : Runner d (k^2) 1 c b
  tools : Guard (Reach.Tools d (k^2))
  solve : LensRun.Ready tools.spec c b
  label : Tagger d (2*m)

noncomputable def Device.spec (e : Device d m k c b) : Gear d m k :=
  ⟨e.read.routine.spec,e.tools.spec,e.label.labels.spec⟩

namespace LensRun
open Local.Lens
def endFee (m q c : ℕ) := meterFee m q c + checkFee q

def endAt (e : Runner d q 1 c b) (s : Seats m q) (z : Selector m) :
    FF' (endTest s.spec z.spec e.routine.spec (Fin 2)) id (endFee m q c) (b+72) := by
  let u := (measureAt e s z).mono (c':=endFee m q c) (by unfold endFee;omega) le_rfl
  let h (R : Routing q) := (terminalAt s R 2).mono (d:=endFee m q c) (by unfold endFee;omega) le_rfl
  unfold endTest inspect
  refine (FF'.bind (next:=id) (b':=26) (FF'.after EC.fst u).retain
    (q:=fun C => takeFlow ((Lens.terminal s.spec C (Fin 2)).withData
      (Lens.read d m q (Mat (Line m) (Fin 2))) (fun _ => .seq .fst .fst)))
      (fun R => ?_)).pad (b:=b+72) (by omega)
  exact ((h R).around (g:=fun _ => .seq .fst .fst) (EC.pair .snd (.seq .fst .snd))
    (fun _ => EC.seq .fst .fst)).forest.pad

end LensRun

namespace Visit
variable {W A : Wire} {I : Type} {P : Code W A} {u : Watch A I}

@[macro_inline] def focusAt (r : EC P c a) (f : FF' u id c b) :
    FF' (focus P u) id c (a+b+8) := by
  let x := (FF'.after r f).retain
  exact (x.bind (next:=id) (b':=2)
    (q:=fun i => Flow.send (V:=fun _ : I => W) i .fst)
    (fun i => FF'.send (view:=id) (V:=fun _ : I => W) i EC.fst)).pad (b:=a+b+8) (by omega)

@[macro_inline] def bothAt {p : Fin 2 → Watch W (Option I)}
    (f : ∀ i, FF' (p i) id c b) : FF' (both p) id c (2*b+4) := by
  unfold both
  refine (FF'.split (view:=id) (b:=b+3) (f 0) (fun _ => ?_)
    (fun i => ?_)).pad (b:=2*b+4) (by omega)
  · exact FF'.bind (next:=id) (b':=2) (f 1)
      (fun y => FF'.label (view:=id) (y.map (Prod.mk 1)))
  · exact (FF'.label (view:=id) (some (0,i))).pad (by omega)

end Visit
end Rank2.OnlineLocal
