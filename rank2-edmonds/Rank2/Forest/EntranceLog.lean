import Rank2.Forest.RebuildBoundary
import Rank2.Forest.Construction
import Rank2.Forest.Reset
import Rank2.Forest.OriginScan

/-! Entering a new interval. The labels contain a new set of
permanent obstructions, an archive of seed discrepancies, and the
outcome of a full search of the first table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Run Code
open scoped Classical

def Berth.promote {m p : ℕ} (B : Berth m p) (k : B.state.Remedy) : Berth m p :=
  ⟨Memory.promote k.val k.property,B.pins⟩

structure EntranceLog {m p : ℕ} (n : ℕ) (B : Berth m p) where
  remedy : B.state.Remedy
  archive : Archive (B.promote remedy).state
  first : Option (Fin n × Badge m p)

namespace EntranceLog
variable {m n p c h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A : Wire} {x : A K} {B : Berth m p} {v : Probe p K} {r : EntranceLog n B}
    {C : Mid m K} {R : EntryTable m p K} {L : Matrix (Fin n) (Line m) K}
    {q : Reader A (Key m (Channel p) Unit)} {f : Bank A (Fin n) (Line m)}
    {y : Code A (Forecast.Rows m)}

abbrev home (r : EntranceLog n B) := B.promote r.remedy

structure Valid (g : Gauge K) (c : ℕ) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v : Probe p K)
    (r : EntranceLog n B) : Prop where
  safe : r.home.Safe g c C R v
  old : r.home.state.Original C R v
  full : r.archive.Full C R v
  valid : r.archive.Valid C R v
  result : Sight.Primary r.home.state C R v v L r.first

def launch (B : Berth m p) (q : Reader A (Key m (Channel p) Unit))
    (f : Bank A (Fin n) (Line m)) (y : Code A (Forecast.Rows m)) :
    Select A (EntranceLog n B) :=
  (B.state.reset (fun i j => q (.terminal i (.inl j))) B.pins).bind fun t =>
    let Y := (B.promote t).state
    (Y.teach q y).bind fun l =>
      let s : Sight A Y := ⟨l,y,q⟩
      (Archive.construct s).bind fun a =>
        (s.search f id (Forecast.project Y.cover f y)).bind fun u =>
          .label ⟨t,a,u⟩

def launchW (m n p : ℕ) :=
  m*(2*p)*23 + ((Road.price m + Seal.scanW m 4) + (Archive.budget m + Sight.firstCost m 4 20 n (m*2)))

def launchH (h : ℕ) :=
  max (4*h+7) (max (Sample.peak h) (max (Archive.height h) (max (4*h+7) (Sight.peak h))))

theorem launched (hb : B.Safe g c C R v) (hq : Supplies g q x (Board.place C R v v).read 4 h)
    (hf : Delivers g f x L 4 h)
    (hy : Cost g y x (PredictionCode.measured B.state.cover.parent C (R*v) (levels m)) 0 h)
    (hh : 2 ≤ h) :
    Selects g (launch B q f y) x (Valid g c L C R v) (launchW m n p) (launchH h) := by
  have hr : Delivers g (fun i j => q (.terminal i (.inl j))) x R 4 h := fun _ _ => hq _
  have he := Memory.reset_ok hb.prepared hb.canonical hr hb.pointers
  unfold launch launchW launchH
  refine he.bind ?_
  intro t ht
  let Y := (B.promote t).state
  have hu := Memory.taught ht.good hq hy (by decide) hh
  refine hu.bind ?_
  intro l hl
  let s : Sight A Y := ⟨l,y,q⟩
  have hs : s.Ready g x C R v v 4 h := ⟨ht.good,hl,hy,hq,le_rfl,hh⟩
  have hp := Forecast.projected (hF := Y.cover) ht.good.valid hy hf
  refine (Archive.constructed hs).bind ?_
  intro a ha
  have hx := hs.searched (e := id) hf hp (fun h => h)
  rw [Fintype.card_fin,show Fintype.card (Line m) = m*2 by simp [Line]] at hx
  refine hx.map ?_
  intro u hu
  exact ⟨⟨ht.good,ht.pivot,hb.probe,hb.pointers⟩,ht,ha.1,ha.2,hu⟩

end EntranceLog
end Rank2.Forest
