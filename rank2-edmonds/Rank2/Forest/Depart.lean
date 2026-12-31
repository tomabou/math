import Rank2.Forest.Trip

/-! A positive pass selects the old anchors and makes one actual
trial at the simultaneous displacement proposed by the batch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso.Delay Code Run Circuit
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m n p} {s : Lane m p} {l : Spool s n K}
    {A D : Wire} {a : A K} {b : D K} {r : Registers A s d n}
    {q : Handler m n p s.delay}

structure Departure (s : Lane m p) where
  anchors : Fin m → Fin 2
  flight : Flight s.Y

namespace Departure
open Rates

variable {o : Visit s.Y} {e : Departure s} {y : Fin m → K}

abbrev size (e : Departure s) := count e.flight.scope

def expense (f : Rates) (j : Design m n p) (o : Visit s.Y) (e : Departure s) :=
  m*(f.charge j+2) +
  o.fare f.inner f.η (f.charge j) (Rates.fuel m) (f.prices j).bill e.flight.scale +
  Retry.Deck.expense m

def peak (f : Rates) (j : Design m n p) (c d h : ℕ) :=
  let t := f.front j h
  max t (max (max (Ballot.respondH t) (f.innerP.eval (c+t+d+m))) (f.tripH j c h))

structure Ready (o : Visit s.Y) (g : Gauge K) (c : ℕ) (C : Mid m K)
    (R : EntryTable m p K) (v u : Probe p K) (x : Fin m → K)
    (e : Departure s) (y : Fin m → K) : Prop where
  valid : e.flight.Valid g c C R v u (s.guards e.anchors) x y
  charged : o.demand + o.volume ≤ e.flight.ledger.size

/-- These purely combinatorial tests also hold on every successful
continuation outside the algebraic hypotheses of the correctness proof. -/
def legal (e : Departure s) :=
  e.flight.ledger.Proper ∧
  ∀ i ∈ e.flight.ledger.processed, s.Y.forest.selected i = true

omit [DecidableEq K] in
theorem legal_of {t : ℕ} {U : Probe p K} {tags : List (Test (Key m (Channel p) Unit))}
    (he : e.flight.Valid g t C R v U tags x y) : legal e := by
  obtain ⟨S,hS⟩ := he.move
  have hm := he.result _ _ ⟨S,hS,Board.shifted ..⟩
  exact ⟨hm.recorded.proper,hm.recorded.selected⟩

def depart (_j : Design m n p) (T : Assets f d m p) (r : Registers A s d n)
    (q : Handler m n p s.delay) (o : Visit s.Y) :
    Flow A (fun _ : Departure s => Point m) :=
  (s.Y.selectPins (r.depot q).base).bind fun i =>
    (o.travel s.berth.pins T.hd r.grid (r.depot q) T.jobs T.engine (Rates.fuel m)
      (tests m) (s.guards i)).bind fun b =>
      b.2.deck.dispatch.bind fun t =>
        let e := (⟨i,Visit.flightFrom s.berth.pins b t⟩ : Departure s)
        if legal e then .send e .arg else .fail

theorem departed (T : Assets f d m p)
    (hw : Watching f j r q g a c u h z x L C R v l)
    (ho : o.Valid j.single j.limit C R v l.u) (hm : 0 < o.demand) :
    Flows g (depart j T r q o) a (fun e y w =>
      Ready o g c C R v l.u x e y ∧ w ≤ expense f j o e)
      (peak f j c d h) := by
  have hb := hw.now.good.safe
  have hc := hw.now.profile.first.trans (hw.now.profile.bound.trans
    ((f.h_table j h).trans (f.table_front j h)))
  have hf := Memory.selectPins_ok hb.prepared.kept hw.depot.base
  unfold depart peak
  refine Flows.bind hf ?_
  rintro i _ w ⟨⟨hi,rfl⟩,hw'⟩
  have hg := hw.now.profile.alphabet
  have ht := Visit.traveled ho hb.prepared hb.pointers T.ready hw.depot T.hd
    hw.view.grid.meets hg hc hw.low ((by decide : 2 ≤ 4).trans (f.fee j))
    (by unfold tests;omega) (Rates.fuel_le m) hw.depot.center
    (Lane.clear hw.now hi) (hw.trip T hi) hm
  refine ht.bind_same ?_
  rintro b y t ⟨hy,ht⟩
  have hv := hy.flight_valid ho hg.2
  have hh : Fintype.card s.Y.nodes ≤ m := s.Y.cover.bound.trans (Charge.count_le _)
  have hm : b.2.deck.extra.length ≤ 72712*m :=
    hy.2.accepted.deck.length.trans hv.bounded
  have hi := Retry.Deck.dispatched g y b.2.deck hh hm
  refine Flows.bind_same (Flows.weaken hi (Nat.zero_le _)) ?_
  rintro a' y' k ⟨⟨ha,he⟩,hk⟩
  subst a' y'
  dsimp only
  rw [ite_eq_left (legal_of (e := ⟨i,Visit.flightFrom s.berth.pins b b.2.deck.book⟩) hv)]
  refine Flows.send (w:=0) ⟨rfl,le_rfl,Nat.zero_le _⟩ ⟨⟨hv,Visit.basic_le ..⟩,?_⟩
  rw [Nat.add_zero,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add hw' ht) hk

omit [DecidableEq K] in
theorem Ready.point (he : Ready o g c C R v l.u x e y)
    (hu : c ≤ u) (hx : Stage.Bounded g u x) : Stage.Bounded g u y :=
  fun i => (he.valid.fresh i).trans (max_le hu (hx i))

omit [DecidableEq K] in
theorem Ready.volume (he : Ready o g c C R v l.u x e y) :
    o.volume ≤ 3*e.flight.scale :=
  (Nat.le_add_left ..).trans (he.charged.trans he.valid.unit)

omit [DecidableEq K] in
theorem Ready.gap (he : Ready o g c C R v l.u x e y)
    (j : Design m n p) (ho : o.Advance j.single j.gap) :
    j.gap ≤ 8*e.flight.ledger.size := by
  have hd := he.charged
  unfold Visit.Advance at ho
  split at ho
  · next hh => have := j.terms.one hh; omega
  · omega

end Departure
end Rank2.Forest.Epoch
