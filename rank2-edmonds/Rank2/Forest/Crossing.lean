import Rank2.Forest.PassRun

/-! The committed displacement and its two charts. Everything
needed to validate a new boundary can be stated with reference
to these two charts. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}

structure Crossing (e : Departure s) (d n : ℕ) (K : Type) where
  z : Fin d → K
  x : Fin m → K
  y : Fin m → K
  L : Matrix (Fin n) (Line m) K
  C : Mid m K
  R : EntryTable m p K
  v : Probe p K
  spool : Spool s n K
  S : Mid m K
  factor : Change m n p e.size K
  held : Held m n p (s.delay+e.size) K

namespace Crossing
variable {M : Crossing e d n K}

abbrev left (M : Crossing e d n K) := moveL M.C M.S M.L
abbrev mid (M : Crossing e d n K) := advance M.C M.S
abbrev right (M : Crossing e d n K) := moveR M.C M.S M.R
abbrev earlier (M : Crossing e d n K) := M.spool.u
abbrev parcel (M : Crossing e d n K) := e.tuple M.y M.factor M.held M.right M.v M.earlier

structure Correct (f : Rates) (j : Design m n p) (g : Gauge K)
    (c u h : ℕ) (M : Crossing e d n K) : Prop where
  start : Sitting f j s g c u h M.z M.x M.L M.C M.R M.v M.spool
  profile : Profile g c u h M.z M.y M.left M.mid M.right
  motion : Departure.Motion f j g h M.x M.y M.L M.C M.R e M.S M.factor M.held
  valid : e.flight.Valid g c M.C M.R M.v M.earlier (s.guards e.anchors) M.x M.y

theorem crossed (hs : Sitting f j s g c u h M.z M.x M.L M.C M.R M.v M.spool)
    (hr : Roof g u h M.x M.L M.C M.R)
    (hm : Departure.Motion f j g h M.x M.y M.L M.C M.R e M.S M.factor M.held)
    {o : Visit s.Y}
    (he : Outcome.Positive j g c M.x M.C M.R M.v M.earlier o e M.y) :
    Correct f j g c u h M :=
  ⟨hs,hs.profile.move hr hm.quiet (he.departure.point hs.profile.first hs.profile.point),
    hm,he.departure.valid⟩

namespace Correct

theorem moved (hc : Correct f j g c u h M) :
    e.flight.Movement M.C M.mid M.R M.right M.v M.earlier (s.guards e.anchors) :=
  hc.valid.result _ _ ⟨M.S,hc.motion.target,Board.shifted ..⟩

theorem compatible (hc : Correct f j g c u h M) : s.Y.Compatible M.mid M.right M.v :=
  (Lane.recovered hc.moved.old).1

theorem saved (hc : Correct f j g c u h M) : s.book.Valid M.mid M.right M.earlier :=
  (Lane.recovered hc.moved.old).2.1

theorem pins (hc : Correct f j g c u h M) : s.berth.pins.Valid M.right :=
  (Lane.recovered hc.moved.old).2.2

theorem current (hc : Correct f j g c u h M) :
    Dense g (f.tableH j h) M.left M.mid M.right :=
  hc.profile.dense.mono (f.h_table ..)

theorem live (hc : Correct f j g c u h M) :
    Small g (f.tableH j h) (M.right*M.v) :=
  hc.profile.image f j (hc.start.good.safe.probe.mono (s.Y.allowance_le _))

theorem former (hc : Correct f j g c u h M) :
    Small g (f.tableH j h) (M.right*M.earlier) :=
  hc.profile.image f j hc.start.good.probe

theorem service (hc : Correct f j g c u h M) (he : s.delay+e.size ≤ j.block) :
    f.Service j (f.device j (s.delay+e.size) he) g (f.tableH j h)
      M.held M.left M.mid M.right :=
  f.serves j he hc.motion.base hc.current

theorem fresh (hc : Correct f j g c u h M) (he : s.delay+e.size ≤ j.block) :
    Cup.Fresh (f.device j (s.delay+e.size) he) g (f.tableH j h)
      M.held M.factor M.L M.C M.R M.S e.perm M.x M.y
      f.c j.block j.step j.w j.H f.slow f.η f.accessP f.cacheP :=
  ⟨f.cache,hc.motion.bounded,hc.motion.applied,hc.start.old,hc.current,hc.service he⟩

end Correct
end Crossing
end Rank2.Forest.Epoch
