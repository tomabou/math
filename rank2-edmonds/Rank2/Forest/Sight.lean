import Rank2.Forest.Examine

/-!
# A reusable interface for converting a projected discrepancy
The projection and the forest advice are shared by every request
of a pass. An individual row may be supplied by a lazy reader.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit PairScan

structure Sight (A : Wire) {m p : ℕ} (Y : Memory m p) where
  advice : Y.Advice
  rows : Code A (Forecast.Rows m)
  q : Reader A (Key m (Channel p) Unit)

namespace Sight
variable {m p w h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {x : A K} {Y : Memory m p}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {a : Left m K} {s : Sight A Y} {j : Line m}

structure Ready (s : Sight A Y) (g : Gauge K) (x : A K) (C : Mid m K)
    (R : EntryTable m p K) (v u : Probe p K) (w h : ℕ) : Prop where
  prepared : Y.Prepared C R v
  taught : Y.Taught C R v s.advice
  table : Cost g s.rows x (PredictionCode.measured Y.cover.parent C (R*v) (levels m)) 0 h
  base : Supplies g s.q x (Board.place C R v u).read w h
  lower : 4 ≤ w
  small : 2 ≤ h

def middle (s : Sight A Y) : Bank A (Line m) (Line m) := fun i j => s.q (.core i j)

def current (s : Sight A Y) : Bank A (Line m) Unit :=
  fun i _ => s.q (.terminal i Board.live)

def ask (s : Sight A Y) (r : Bank A Unit (Line m)) (j : Line m) :=
  Y.notice s.advice s.rows s.q r j

def work (m w : ℕ) := captureW (levels m) (4*w+3)
def peak (h : ℕ) := Sample.peak (4*h+7)

theorem Ready.mid (hs : s.Ready g x C R v u w h) :
    Delivers g s.middle x C w h := fun _ _ => hs.base _

theorem Ready.live (hs : s.Ready g x C R v u w h) :
    Delivers g s.current x (R*v) w h := fun _ _ => hs.base _

theorem Ready.asked {r : Bank A Unit (Line m)}
    (hs : s.Ready g x C R v u w h) (hr : Delivers g r x a (4*w+3) (4*h+7))
    (he : (a * Y.forest.Q C (R*v)) () j ≠ 0) :
    Selects g (s.ask r j) x (Y.Notes j a C R v)
      (work m w) (peak h) :=
  Memory.noticed hs.prepared hs.taught (hs.table.weaken le_rfl (by omega))
    (fun i => (hs.base i).weaken (by omega) (by omega)) hr
    (by have := hs.lower; omega) (by omega) he

def atRow (s : Sight A Y) (i j : Line m) :=
  s.ask (fun _ => s.middle i) j

theorem Ready.at_entry (hs : s.Ready g x C R v u w h) {i : Line m}
    (he : (C*Y.forest.Q C (R*v)) i j ≠ 0) :
    Selects g (s.atRow i j) x (Y.Notes j (Space.atRow C i) C R v)
      (work m w) (peak h) := by
  refine hs.asked (fun _ k => (hs.mid i k).weaken (by omega) (by omega)) ?_
  rw [show Space.atRow C i = pickRow C i from rfl,←pickRow_mul]
  exact he

def twice (s : Sight A Y) (k i j : Line m) :=
  s.ask (contrast s.current s.middle k i) j

theorem Ready.twice (hs : s.Ready g x C R v u w h) {i k : Line m}
    (he : (detector (R*v) k i * C * Y.forest.Q C (R*v)) () j ≠ 0) :
    Selects g (s.twice k i j) x (Y.Notes j (detector (R*v) k i * C) C R v)
      (work m w) (peak h) :=
  hs.asked (contrasted hs.live hs.mid _ _) he

end Sight
end Rank2.Forest
