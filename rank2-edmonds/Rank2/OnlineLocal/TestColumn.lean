import Rank2.OnlineLocal.ReachCore
import Rank2.Reach.Collect

/-! Resolve and test one potential obstruction of the current
projector. Explicit extraction uses just one column of the possibly
sparse right-hand side. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Border
open Online Reach
variable {m d a b c : ℕ} {J : Type} [Address J] [Fintype J] {e : Tools d m}

@[macro_inline] def sampleRun {u : SolveC m} (s : EC u c b) (hc : 128 ≤ c) :
    EC (sample u) c (b+160) := by
  let v : EC (diag m) c 4 := (diagonal m).mono hc le_rfl
  emit_ec [@times,v,s]

@[macro_inline] def projected {u : SolveC m} (s : EC u c b) (hc : 128 ≤ c) :
    EC (project u) c (b+64) := by emit_ec [@times,s]

@[macro_inline] def sampleAt (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (hc : 128 ≤ c) : EC (candidate e) c (a+b+176) := by
  let y : EC (sample e.solve) c (b+160) := sampleRun s hc
  emit_ec [v,y]

def dataAt (d : ℕ) (i : Place m J) : EC (examine d i) 128 16 := by emit_ec

@[macro_inline] def tryAt (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (i : Place m J) (hc : 128 ≤ c) :
    EC (trial e i) c (a+b+196) :=
  (((dataAt d i).mono hc le_rfl).seq (sampleAt (e:=e) v s hc)).pad (by omega)

@[macro_inline] def testAt (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (i : Place m J) (hc : a+b+256 ≤ c) :
    EC (test e i) c 0 := by
  let y : EC (trial e i) c (a+b+196) := tryAt (e:=e) v s i (by omega)
  let l : EC (Code.seq .snd .fst : Code (Question d m J) (LMat m)) c 3 := .seq .snd .fst
  let t := times l (y.seq .snd) (by
    rw [show Listing.fee (Line m) = 3 from rfl,show Listing.fee Unit = 1 from rfl]
    omega)
  let r := (t.atIdx i.1 (by rw [show Listing.fee (Line m) = 3 from rfl];omega)).atIdx ()
    (by omega)
  exact EC.cond (r.isZero (by omega))
    (fun _ => .flag false (by omega)) (fun _ => .flag true (by omega)) (by omega)

def backup (d m : ℕ) (J : Type) : EC (fallback d m J) 128 7 := by emit_ec
def storeAt (k : Line m) : EC (store k) 128 9 := by emit_ec
def blankAt (d m : ℕ) (J : Type) : EC (blank d m J) 128 9 := by emit_ec

end Rank2.OnlineLocal.Border
