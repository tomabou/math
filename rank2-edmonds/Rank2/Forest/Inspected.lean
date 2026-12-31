import Rank2.Forest.Inspection
import Rank2.Forest.QueueTests

/-! A complete first, second and third table pass. A first-table
violation can bypass all later checks. -/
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

namespace Inspection

abbrev Need (n : ℕ) (s : Lane m p) := (Fin n × Badge m p) ⊕ Ballot s.Y

def Readout (j : Design m n p) (s : Lane m p) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K) : Need n s → Prop
  | .inl t => t.2.Valid s.Y.forest.active (Board.place C R v u) (pickRow L t.1)
  | .inr o => L*s.Y.forest.Q C (R*v) = 0 ∧ o.Valid j.limit C R v u

def judge (f : Rates) (j : Design m n p) (r : Registers A s d n)
    (q : Handler m n p s.delay) (y : Sight A s.Y) : Select A (Need n s) :=
  (primary r y).bind fun
    | some t => .label (.inl t)
    | none => (poll f j r q y).bind fun o => .label (.inr o)

theorem judged {y : Sight A s.Y} (hw : Watching f j r q g a c u h z x L C R v l)
    (hy : y.Ready g a C R v l.u (f.charge j) (f.screen j h)) :
    Selects g (judge f j r q y) a (Readout j s L C R v l.u)
      (mainW f j (Fintype.card s.I) + work f j (Fintype.card s.I))
      (max (mainH (f.screen j h)) (peak f j h)) := by
  refine (first hw hy).bind ?_
  rintro (_|t) ht
  · exact (polled hw hy).map fun _ hv => ⟨ht,hv⟩
  · exact Selects.label ht

def begin (f : Rates) (j : Design m n p) (r : Registers A s d n)
    (q : Handler m n p s.delay) (y : Code A (Forecast.Rows m)) : Select A (Need n s) :=
  (s.Y.teach (r.depot q).base y).bind fun i => judge f j r q ⟨i,y,(r.depot q).base⟩

def price (f : Rates) (j : Design m n p) (i : ℕ) :=
  (Road.price m + Seal.scanW m (f.charge j)) + (mainW f j i + work f j i)

def heightB (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (Sample.peak (f.screen j h)) (max (mainH (f.screen j h)) (peak f j h))

theorem began {y : Code A (Forecast.Rows m)}
    (hw : Watching f j r q g a c u h z x L C R v l)
    (hy : Cost g y a (Forecast.table s.Y C R v) 0 (f.screen j h)) :
    Selects g (begin f j r q y) a (Readout j s L C R v l.u)
      (price f j (Fintype.card s.I)) (heightB f j h) := by
  have hc := f.front_screen j h
  have hq := (hw.depot.weaken le_rfl hc).base
  have hh := hw.low.trans hc
  have ht := hw.now.good.safe.prepared
  refine (Memory.taught ht hq hy (f.fee _) hh).bind ?_
  exact fun _ hi => judged hw ⟨ht,hi,hy,hq,f.fee _,hh⟩

def inspect (f : Rates) (j : Design m n p) (r : Registers A s d n)
    (q : Handler m n p s.delay) : Select A (Need n s) :=
  (Flow.fixed (Forecast.compute s.Y (r.depot q).base)).survey fun _ =>
    begin f j (r.pull .fst) q .snd

def tablesW (f : Rates) (j : Design m n p) (i : ℕ) :=
  Forecast.cost m (f.charge j) + price f j i

def scanW (f : Rates) (j : Design m n p) (i : ℕ) :=
  tablesW f j i + QueueOrder.price m

def scanH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (Forecast.high m (f.front j h)) (heightB f j h)

theorem inspected_tables (hw : Watching f j r q g a c u h z x L C R v l) :
    Selects g (inspect f j r q) a (Readout j s L C R v l.u)
      (tablesW f j (Fintype.card s.I)) (scanH f j h) := by
  have hv := Forecast.computed s.Y hw.depot.base ((by decide : 1 ≤ 4).trans (f.fee j))
  have ha : Arrives g (Flow.fixed (Forecast.compute s.Y (r.depot q).base)) a
      (fun _ t => t = Forecast.table s.Y C R v) (Forecast.cost m (f.charge j))
      (Forecast.high m (f.front j h)) :=
    Arrives.send hv.run rfl
  refine ha.survey ?_
  rintro _ _ rfl
  have he := (f.predict_rows j h).trans ((f.rows_pivots j h).trans (f.pivots_screen j h))
  exact began (hw.pull (Ref.fst ..)) (Cost.snd a (hv.low.mono he))

theorem inspected (hw : Watching f j r q g a c u h z x L C R v l) :
    Selects g (inspect f j r q) a (Readout j s L C R v l.u)
      (scanW f j (Fintype.card s.I)) (scanH f j h) :=
  (inspected_tables hw).weaken (Nat.le_add_right ..) le_rfl

end Inspection
end Rank2.Forest.Epoch
