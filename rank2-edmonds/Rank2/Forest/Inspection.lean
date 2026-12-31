import Rank2.Forest.Watching
import Rank2.Forest.QueueTarget
import Rank2.Forest.SlotPanel
import Rank2.OnlineShelf.Poll

/-! Run the three exterior tests with a single computed table of
predictions. A nonempty normalized main basis needs only its pivot
columns for the first two. -/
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

variable {y : Sight A s.Y}

def primary (r : Registers A s d n) (y : Sight A s.Y) :=
  y.search r.first s.e (Cup.projected s.Y s.e (.seq r.cache .fst) y.rows)

def mainW (f : Rates) (j : Design m n p) (i : ℕ) :=
  Sight.firstCost m (f.charge j) 20 n i

def mainH (w : ℕ) := max (4*w+7) (Sight.peak w)

theorem first (hw : Watching f j r q g a c u h z x L C R v l)
    (hy : y.Ready g a C R v l.u (f.charge j) (f.screen j h)) :
    Selects g (primary r y) a (Sight.Primary s.Y C R v l.u L)
      (mainW f j (Fintype.card s.I)) (mainH (f.screen j h)) := by
  have ht := f.h_screen j h
  have hc := Cup.delivered (e := s.e) (M := L) hw.view.cache.left.meets
    hy.prepared.valid (hw.now.profile.dense.left.mono ht) hy.table
  have hr := hy.searched (hw.first.weaken le_rfl (f.front_screen ..)) hc
    hw.now.good.reserve.primary
  rw [Fintype.card_fin] at hr
  exact hr

def indexOn (f : Rates) (_j : Design m n p) (r : Registers A s d n) :=
  OnlineBristle.indexOn f.panelKit s.Y s.e (Code.get r.main)

def index (f : Rates) (j : Design m n p) (r : Registers A s d n) :=
  indexOn f j r (Ballot.targets s.Y j.limit)

def pollOn (f : Rates) (j : Design m n p) (r : Registers A s d n)
    (q : Handler m n p s.delay) (y : Sight A s.Y)
    (S : Finset s.Y.nodes) : Select A (Ballot s.Y) :=
  let b := Code.get r.live
  let t := Cup.projected s.Y s.e (.seq r.cache .snd) y.rows
  if j.single then
    Reserve.pollOn s.tracks s.book y s.e b t
      (Canvas.shelves s.cover.panels (s.cover.view r.cloth) y.rows) S
  else
    OnlineShelf.pollOn q r.held y s.tracks s.book s.e b t (indexOn f j r S) S

def poll (f : Rates) (j : Design m n p) (r : Registers A s d n)
    (q : Handler m n p s.delay) (y : Sight A s.Y) : Select A (Ballot s.Y) :=
  (QueueTarget.run s.Y j.limit).bind (pollOn f j r q y)

def work (f : Rates) (j : Design m n p) (i : ℕ) :=
  20*m + if j.single then Reserve.pollCost m (f.charge j) 20 i
  else Bristle.work f.slow f.η m j.block j.limit
    (2*m*i+i*Bristle.capacity f.panels f.η m j.limit) (f.charge j) i

def peak (f : Rates) (j : Design m n p) (h : ℕ) :=
  Bristle.peak (f.screen j h) (f.panelP.eval (m+j.limit+f.pivots j h))
    (f.readH j (f.tableH j h))

theorem polled (hw : Watching f j r q g a c u h z x L C R v l)
    (hy : y.Ready g a C R v l.u (f.charge j) (f.screen j h)) :
    Selects g (poll f j r q y) a (fun i => i.Valid j.limit C R v l.u)
      (work f j (Fintype.card s.I)) (peak f j h) := by
  have ht := f.h_screen j h
  have hc := Cup.delivered (e := s.e) (M := C) hw.view.cache.right.meets
    hy.prepared.valid (hw.now.profile.dense.core.mono ht) hy.table
  have hv := hw.live.weaken (show 4 ≤ 20 by decide) (show f.front j h ≤ 4*f.screen j h+7 by
    have := f.front_screen j h;omega)
  have hr := hw.now.good.reserve
  unfold poll work
  refine ((QueueTarget.exact_mask g a s.Y j.limit).bind ?_).weaken le_rfl (max_le (Nat.zero_le _) le_rfl)
  rintro _ rfl
  unfold pollOn
  dsimp only
  by_cases he : j.single = true
  · rw [ite_eq_left he,ite_eq_left he]
    obtain ⟨hl,hb⟩ := hw.now.good.cloth he
    have hp := (hb.pull hw.view.cloth.right.meets).equips (k := j.limit) hl hy.prepared.valid hy.table
    exact (hr.polled hy hv hc hp).weaken le_rfl ((le_max_right ..).trans (le_max_right ..))
  rw [ite_eq_right he,ite_eq_right he]
  have hs := f.select (Y:=s.Y) (e:=s.e) (y:=Code.get r.main) (k:=j.limit)
    K g a (f.pivots j h) l.U hr.reduced (hw.view.main.direct hw.now.good.main)
    (hw.now.profile.low.trans ((f.h_table ..).trans (f.table_pivots ..)))
  exact OnlineShelf.polled f.positive f.charges.pos hw.service hw.view.held.meets hr hy hv hc hs

end Inspection
end Rank2.Forest.Epoch

