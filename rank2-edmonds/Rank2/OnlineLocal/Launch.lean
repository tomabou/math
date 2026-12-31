import Rank2.OnlineLocal.Classify
import Rank2.UniformForest.Finish
import Rank2.OnlineLocal.End
import Rank2.OnlineLocal.Heads
import Rank2.Begin.Compute

/-! Initial allocation and one execution of the complete comparison
cycle. The work of constructing its finite control state is charged
once, and the pass loop pays separately for every visited header. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Launch
open Online Local Local.Improve Session
variable {d n p m k c b : ℕ}

structure Machine (d m k c b : ℕ) where
  loop : Session.Worker d m k c b
  alphabet : 2*m ≤ d
  last : Exit.Worker d (width k) c b

noncomputable def Machine.gear (e : Machine d m k c b) : Gear d m k :=
  ⟨e.loop.gear,e.alphabet,e.last.read.routine.spec,e.last.kit.spec⟩

def baseAt (e : Machine d m k c b) (n p : ℕ) :
    EC (immutable e.gear n p) 2048 (p*213+128) := by
  let r := e.loop.pass.label.compress e.alphabet p
  let x : EC (writeFile (Improve.Data d n p m) m) 2048 9 := by emit_ec
  let y : EC (Keys.blank (A:=Improve.Data d n p m) (2*m)) 2048 2 := by emit_ec
  exact (EC.pair (EC.pair .fst (EC.pair (.seq .snd (.seq .snd .fst))
    (EC.seq (.pair .fst (.seq .snd (.seq .snd .snd))) r))) (EC.pair x y)).pad (by omega)

def seedAt (e : Machine d m k c b) (n p : ℕ) :
    EC (setup e.gear n p) 2048 (p*213+4*toll m+172) := by
  let u := (DeltaRun.blankAt (Improve.Data d n p m) m).mono (d:=2048) (by decide) le_rfl
  let v := (Stock.start (Improve.Data d n p m) k (7*m)).mono (d:=2048) (by decide) le_rfl
  exact (EC.pair (EC.pair (baseAt e n p) u) (EC.pair (.seq .snd .fst) v)).pad (by omega)

def fee (m k c b : ℕ) := Session.fee m k c b + Exit.fee m (width k) c + 2048
def setupExtra (m k p b : ℕ) := p*213+4*toll m+172+
  (k^2*Session.overhead m b+2 + ((2*m)*(toll m+16)+40) + 1)+1

def scan (e : Machine d m k c b) (n p : ℕ) :
    FF' (Improve.scan e.gear n p) result (fee m k c b) (setupExtra m k p b) := by
  let z := headers m k
  let s := Session.scanAt e.loop n (k^2) z.val
  let a := FF'.charge z (headers_cost m k) s
  have hr : Session.fee m k c b ≤ fee m k c b := by unfold fee;omega
  have hs : 2048 ≤ fee m k c b := by unfold fee;omega
  unfold Improve.scan
  rw [←headers_val]
  exact FF'.after ((seedAt e n p).mono hs le_rfl) (a.mono hr le_rfl)

def extra (m k p b : ℕ) := setupExtra m k p b+price m+2*b+216

def raw (e : Machine d m k c b) (n p : ℕ) :
    EC (program e.gear n p) (fee m k c b) (extra m k p b) := by
  have h : Exit.fee m (width k) c ≤ fee m k c b := by unfold fee;omega
  have ht : 64 ≤ fee m k c b := by unfold fee;omega
  let u := (scan e n p).retain
  let y := u.bind (q:=fun z =>
    Forest.Flow.after .fst (Verify.conclude e.gear.read e.gear.solve p z))
    (next:=id) (b':=1+(price m+2*b+192)+1)
    (fun z => FF'.after EC.fst ((Exit.endAt e.last p z).mono h le_rfl))
  let z := y.compile (k:=fun _ => Code.snd) (fun _ => (Exit.noAt d n p m).mono ht le_rfl)
    (fun _ => EC.snd)
  exact ((EC.pair .arg .arg).seq z).pad (by unfold extra;omega)

end Rank2.OnlineLocal.Launch
