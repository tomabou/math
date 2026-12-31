import Rank2.Forest.Profile

/-! From registered tables to a lazy reader, a principal-square
reader and a first-row accessor. Only the first of these needs
the two images of the old and current probes. -/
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

namespace Registers

def depot (r : Registers A s d n) (q : Handler m n p s.delay) :=
  q.depot.pull (.pair r.held (.pair r.point (.pair r.live r.saved)))

def square (r : Registers A s d n) (q : Handler m n p s.delay) :
    Inner.Boxes A m := fun B =>
  let e := Bundle.atLine (Component.points B)
  .seq r.held (q.part (2*count B) _ _ e e)

def first (r : Registers A s d n) :=
  Bank.pull r.held (Meso.Delay.left m n p s.delay)

end Registers

structure Watching (f : Rates) (j : Design m n p) (r : Registers A s d n)
    (q : Handler m n p s.delay) (g : Gauge K) (a : A K) (c u h : ℕ)
    (z : Fin d → K) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) (l : Spool s n K) : Prop where
  now : Sitting f j s g c u h z x L C R v l
  view : r.Reads g a z x L C R v l
  service : f.Service j q g (f.tableH j h) l.held L C R

namespace Watching

theorem watch (hs : Sitting f j s g c u h z x L C R v l)
    (hh : s.delay ≤ j.block) :
    Watching f j (Registers.access s d n) (f.device j s.delay hh)
      g (pack s z x L C R v l) c u h z x L C R v l :=
  ⟨hs,Registers.opened ..,f.serves j hh hs.good.base hs.old⟩

theorem pull (hs : Watching f j r q g a c u h z x L C R v l) {p : Code D A}
    (hp : Ref g p b a) :
    Watching f j (r.pull p) q g b c u h z x L C R v l :=
  ⟨hs.now,hs.view.pull hp,hs.service⟩

theorem depot (hs : Watching f j r q g a c u h z x L C R v l) :
    Delayed g (r.depot q) a (Board.place C R v l.u) x
      (f.charge j) (f.front j h) (f.costAt j) := by
  have hx := hs.now.profile.point.mono (hs.now.profile.bound.trans (f.h_table j h))
  have ht := hs.service.depot x v l.u hx hs.now.image hs.now.saved
  have hv := hs.view
  exact (ht.pull (hv.held.pair (hv.point.pair (hv.live.pair hv.saved))).meets).weaken
    (f.charge_high _) (f.read_front ..)

theorem square (hs : Watching f j r q g a c u h z x L C R v l) :
    Inner.Boxed g (r.square q) a C (f.part j) (f.front j h) := by
  intro B
  have hn := Charge.count_le B
  have ht : Fintype.card (Line (count B)) ≤ 2*count B := by simp [Line,mul_comm]
  let e := Bundle.atLine (Component.points B)
  have hb := hs.service.part (2*count B) _ _ e e
    (by unfold width;omega) ht ht
  exact (hs.view.held.use hb).weaken le_rfl (f.read_front ..)

theorem first (hs : Watching f j r q g a c u h z x L C R v l) :
    Delivers g r.first a L (f.charge j) (f.front j h) :=
  (hs.view.held.bank (left_ok hs.now.good.base)).weaken (f.entry j hs.now.length)
    (f.entry_front j h hs.now.length)

theorem low (hs : Watching f j r q g a c u h z x L C R v l) : 2 ≤ f.front j h :=
  hs.now.profile.low.trans ((f.h_table ..).trans (f.table_front ..))

theorem live (hs : Watching f j r q g a c u h z x L C R v l) :
    Delivers g (Code.get r.live) a (R*v) 4 (f.front j h) :=
  hs.view.live.direct (hs.now.image.mono (f.table_front ..))

end Watching

end Rank2.Forest.Epoch
