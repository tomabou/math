import Rank2.OnlineLocal.ShapeIndex
import Rank2.OnlineLocal.DeltaEvents
import Rank2.OnlineLocal.Change
import Rank2.Dead.Refresh

/-! The two comparison indices. Repair at retired sites, repair at
new and removed equation slots, or erase a single equation. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.DeltaRun
open Online Local Local.Delta Local.Lens
variable {m d : ℕ}

def bankFee (m : ℕ) := 8*toll m+2112

theorem banks_paid (m : ℕ) : fee m ≤ bankFee m := by unfold fee bankFee;omega

theorem unit_paid (m : ℕ) : 2048+(2+Block.rate m+33) ≤ bankFee m := by
  unfold Block.rate bankFee toll;omega

theorem columns_paid (m : ℕ) : 2048+toll m+(2+Block.rate m+33) ≤ bankFee m := by
  unfold Block.rate bankFee toll;omega

def retiringHere (d : ℕ) (s t : Routing m) :
    EF (retiring (W:=Editor d m) s.spec t.spec) (fee m) (5*toll m+65) := by
  change EF (retiring (W:=Both (Std d m) (Lens.Index m)) s.spec t.spec) _ _
  rw [←Block.indexWire_val]
  let L := Block.indexWire m
  exact (EF'.charge L.cost (Block.indexWire_cost m)
    (retiringAt (Both (Std d m) L.val) s t)).pad (by omega)

def changedHere (d : ℕ) (s t : Records m) (S : Bag (Line m)) :
    EF (toggles (W:=Editor d m) s.spec t.spec S.view) (fee m) (6*toll m+81) := by
  change EF (toggles (W:=Both (Std d m) (Lens.Index m)) s.spec t.spec S.view) _ _
  rw [←Block.indexWire_val]
  let L := Block.indexWire m
  exact (EF'.charge L.cost (Block.indexWire_cost m)
    (togglesAt (Both (Std d m) L.val) s t S)).pad (by omega)

def recoverAt (e : Tagger d (2*m)) (s t : Routing m) :
    EC (recover e.labels.spec s.spec t.spec) (bankFee m) (5*toll m+69) :=
  (EF'.route (b:=3) ((retiringHere d s t).mono (banks_paid m) le_rfl)
    (f:=fun r => Code.seq (script e.labels.spec (identityColumn m) r) .snd)
    (fun r => ((Block.script e (unitCol m) le_rfl r).mono (unit_paid m) le_rfl).seq .snd)).pad (by omega)

def replayAt (e : Tagger d (2*m)) (u : Records m) (r : List (Line m) × List (Line m)) :
    EC (replay e.labels.spec u.spec r) (bankFee m) 5 :=
  ((multiOn e u r.1).mono (columns_paid m) le_rfl).seq
    (.seq ((multiOff e u r.2).mono (columns_paid m) le_rfl) .snd)

def discardAt (e : Tagger d (2*m)) (u : Records m) (i : Line m) :
    EC (discard e.labels.spec u.spec i) (bankFee m) 3 :=
  ((multiOff e u [i]).mono (columns_paid m) le_rfl).seq .snd

def applyAt (e : Tagger d (2*m)) (s t : Records m) (S : Bag (Line m)) :
    EC (applyAll e.labels.spec s.spec t.spec S.view) (bankFee m) (6*toll m+87) :=
  (EF'.route (b:=5) ((changedHere d s t S).mono (banks_paid m) le_rfl)
    (f:=replay e.labels.spec t.spec) (replayAt e t)).pad (by omega)

def blankAt (W : Wire) (m : ℕ) : EC (Lens.init W m) 80 (4*toll m+3) :=
  (EC.pair (Block.init W m (2*m)) (Block.init W m (2*m))).pad (by unfold toll;omega)

def bakeAt (e : Tagger d (2*m)) (s t : Records m) (S : Bag (Line m)) :
    EC (bake e.labels.spec s.spec t.spec S.view) (bankFee m) (11*toll m+170) :=
  (EC.pair
    (.seq (.pair .fst (.seq .snd .fst)) (recoverAt e s.route t.route))
    (.seq (.pair .fst (.seq .snd .snd)) (applyAt e s t S))).pad (by omega)

def disableAt (e : Tagger d (2*m)) (s : Records m) (S : Bag (Line m)) (i : Line m) :
    EC (disable e.labels.spec s.spec S.view i) (bankFee m) 13 :=
  EC.pair (.seq .snd .fst)
    (.seq (.pair .fst (.seq .snd .snd)) (discardAt e s i))

end Rank2.OnlineLocal.DeltaRun
