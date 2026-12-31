import Rank2.OnlineLocal.Review
import Rank2.OnlineLocal.Walk
import Rank2.Cycle.Apply

/-! A charged transition between consecutive passes. The immutable
data, mutable link indices, and cached restricted matrices are kept
in distinct tables. The sparse records remain in the finite control. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Session
open Online Local Local.Cycle Forest Registration
variable {d m k n c b : ℕ}

structure Worker (d m k c b : ℕ) where
  pass : Device d m k c b
  update : Runner d (width k) 2 c b

noncomputable def Worker.gear (e : Worker d m k c b) : Gear d m k :=
  ⟨e.pass.spec,e.update.routine.spec⟩

abbrev Page (m k : ℕ) := Logbook m k (7*m)
abbrev Output (m k n : ℕ) := Page m k × Question n m
noncomputable def control (u : Output m k n) : Control m k n := (book u.1,u.2)

def beginAt (d m k n : ℕ) : EC (beginBatch d m k n) 128 48 := by emit_ec
def endAt (d m k n : ℕ) : EC (endBatch d m k n) 128 48 := by emit_ec
def screenAt (d m k n : ℕ) : EC (screen d m k n) 128 32 := by emit_ec

def reviewAt (d k n : ℕ) (u v : Records m) :
    FF' (review d k n u.spec v.spec) id (toll m+128) 44 :=
  Visit.focusAt ((screenAt d m k n).mono (by omega) le_rfl)
    ((Review.allAt u v n).forest.mono (by omega) le_rfl)

def painter (e : Worker d m k c b) (n : ℕ) (u v : Records m) (f : Bundle m) :
    EC (repaint e.gear n u.spec v.spec f.spec) (DeltaRun.bankFee m) (11*toll m+260) := by
  let z := DeltaRun.bakeAt e.pass.label u v f.skip
  let r : EC (Round.feed d m) 128 72 := by emit_ec
  have h : 128 ≤ DeltaRun.bankFee m := by unfold DeltaRun.bankFee;omega
  exact (EC.pair (EC.pair (EC.seq .fst .fst)
    (EC.seq (EC.seq .fst (r.mono h le_rfl)) z)) .snd).pad (by omega)

def feedbackAt (e : Worker d m k c b) (n : ℕ) (u : Records m) (f : Bundle m) (t : Page m k) :
    FF' (feedback e.gear n u.spec f.spec (book t)) control
      (DeltaRun.bankFee m) (11*toll m+380) := by
  have h : toll m+128 ≤ DeltaRun.bankFee m := by unfold DeltaRun.bankFee;omega
  let y := (reviewAt d k n u t.2).mono (c':=DeltaRun.bankFee m) h le_rfl
  let a := y.bind (q:=fun i => Flow.label (A:=Board d m k n) (book t,i))
    (next:=control) (b':=2) (fun i => FF'.label (view:=control) (t,i))
  exact (FF'.after ((endAt d m k n).mono (by omega) le_rfl)
    (FF'.after (painter e n u t.2 f) a)).pad (by omega)

end Rank2.OnlineLocal.Session
