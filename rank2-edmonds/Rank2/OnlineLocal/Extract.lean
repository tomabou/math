import Rank2.OnlineLocal.Device
import Rank2.Prove.Final
import Rank2.Auto.Emit

/-! Having found a violated left row, examine the columns of the
original right matrix. A successful search lifts one restricted
witness back to the ambient coordinates. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Forest
variable {d m k n p q c b : ℕ}

namespace LensRun
open Local.Lens

def chooseAt (e : Runner d q 1 c b) (s : Seats m q) (p : ℕ) :
    FF' (endTest s.spec (fun _ => true) e.routine.spec (Fin p)) id (endFee m q c) (b+72) := by
  let u := (measureAt e s (Selector.uniform m true)).mono
    (c':=endFee m q c) (by unfold endFee;omega) le_rfl
  let h (R : Routing q) := (terminalAt s R p).mono (d:=endFee m q c) (by unfold endFee;omega) le_rfl
  rw [←Selector.uniform_val m true]
  unfold endTest inspect
  refine (FF'.bind (next:=id) (b':=26) (FF'.after EC.fst u).retain
    (q:=fun C => takeFlow ((Lens.terminal s.spec C (Fin p)).withData
      (Lens.read d m q (Mat (Line m) (Fin p))) (fun _ => .seq .fst .fst)))
      (fun R => ?_)).pad (b:=b+72) (by omega)
  exact ((h R).around (g:=fun _ => .seq .fst .fst) (EC.pair .snd (.seq .fst .snd))
    (fun _ => EC.seq .fst .fst)).forest.pad

end LensRun

namespace Exit
open LensRun Local.Verify

structure Worker (d q c b : ℕ) where
  read : Runner d q 1 c b
  kit : Guard (Reach.Tools d q)
  solve : Ready kit.spec c b

def fee (m q c : ℕ) := endFee m q c + pointFee m q + Assign.fee m q + c + 128

def solveAt (e : Worker d q c b) (s : Seats m q) (j : Fin p) :
    EC (Lens.via s.spec (fun _ => true) e.kit.spec (Fin p) j) (fee m q c) (b+24) := by
  rw [←Selector.uniform_val m true]
  have h : c ≤ fee m q c := by unfold fee;omega
  exact viaAt s (Selector.uniform m true) (e.solve.mono h le_rfl) j (by unfold fee;omega)

def extractAt (e : Worker d q c b) (S : Bag (Fin m)) (p : ℕ) :
    FF (extract e.read.routine.spec e.kit.spec S.view (Fin p))
      (fee m q c) (price m+2*b+144) := by
  have h : 128 ≤ fee m q c := by unfold fee;omega
  let a := ((Assign.one (Verify.Data d m (Fin p)) (Seats.empty m q) S).forest).mono
    (c':=fee m q c) (by unfold fee;omega) le_rfl
  unfold extract Round.prepare
  rw [←Seats.spec_empty]
  refine FF'.pad (a:=price m+34+1+(b+72+(b+28)+1)+1) ?_ (by omega)
  refine FF'.bind (view:=Seats.spec) (b':=b+72+(b+28)+1) a ?_
  intro s
  let y := (chooseAt e.read s p).mono (c':=fee m q c) (by unfold fee;omega) le_rfl
  exact FF'.split (b:=b+28) y (fun _ => FF'.fail.pad (by omega))
    (fun j => (FF'.fixed (EC.pair (.flag true (by omega)) (solveAt e s j))).pad (by omega))

def noAt (d n p m : ℕ) : EC (noMove d n p m) 64 3 := by emit_ec
def rowAt (d p : ℕ) (i : Fin n) (m : ℕ) : EC (selectRow d p i m) 64 32 := by emit_ec

end Exit
end Rank2.OnlineLocal
