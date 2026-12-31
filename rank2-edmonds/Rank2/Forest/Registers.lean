import Rank2.Forest.Epoch
import Rank2.Forest.Reference

/-! The physical layout of an interval. Only labels known to the
combinatorial control are kept out of the numerical registers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso.Delay Code Run

variable {m n p d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {s : Lane m p} {l : Spool s n K} {L : Matrix (Fin n) (Line m) K}
    {C : Mid m K} {R : EntryTable m p K} {v : Probe p K}
    {A B : Wire} {z : Fin d → K} {x : Fin m → K} {g : Gauge K}
    {a : A K} {b : B K}

abbrev Lane.wire (s : Lane m p) (d n : ℕ) :=
  Both
    (Both (Both (Point d) (Both (Point m) (Held m n p s.delay))) (Both
    (Both (Mat (Fin p) Unit) (Mat (Fin p) Unit)) (Both (Mat (Line m) Unit) (Mat (Line m) Unit)))) (Both
    (Both (Mat s.I (Line m)) (Both (Mat s.J (Fin p)) (Mat (Line m) (Line m)))) (Both
    (Both (Mat (Line m) (Fin p)) (Cup.Pair n s.Y s.e)) (Both (Cup.Terminal m s.r) (s.cover.wire))))

def pack (s : Lane m p) (z : Fin d → K) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) (l : Spool s n K) :
    s.wire d n K :=
  (((z,(x,l.held)),((v,l.u),(R*v,R*l.u))),((l.U,(l.W,l.old)),((l.R₀,Cup.pack s.Y s.e L C),(Cup.packRight s.r R,l.cloth))))

structure Registers (A : Wire) (s : Lane m p) (d n : ℕ) where
  grid : Code A (Point d)
  point : Code A (Point m)
  held : Code A (Held m n p s.delay)
  probe : Code A (Mat (Fin p) Unit)
  earlier : Code A (Mat (Fin p) Unit)
  live : Code A (Mat (Line m) Unit)
  saved : Code A (Mat (Line m) Unit)
  main : Code A (Mat s.I (Line m))
  west : Code A (Mat s.J (Fin p))
  old : Code A (Mat (Line m) (Line m))
  baseR : Code A (Mat (Line m) (Fin p))
  cache : Code A (Cup.Pair n s.Y s.e)
  right : Code A (Cup.Terminal m s.r)
  cloth : Code A (s.cover.wire)

namespace Registers

def access (s : Lane m p) (d n : ℕ) : Registers (s.wire d n) s d n where
  grid := .seq (.seq (.fst) .fst) .fst
  point := .seq (.seq (.seq (.fst) .fst) .snd) .fst
  held := .seq (.seq (.seq (.fst) .fst) .snd) .snd
  probe := .seq (.seq (.seq (.fst) .snd) .fst) .fst
  earlier := .seq (.seq (.seq (.fst) .snd) .fst) .snd
  live := .seq (.seq (.seq (.fst) .snd) .snd) .fst
  saved := .seq (.seq (.seq (.fst) .snd) .snd) .snd
  main := .seq (.seq (.snd) .fst) .fst
  west := .seq (.seq (.seq (.snd) .fst) .snd) .fst
  old := .seq (.seq (.seq (.snd) .fst) .snd) .snd
  baseR := .seq (.seq (.seq (.snd) .snd) .fst) .fst
  cache := .seq (.seq (.seq (.snd) .snd) .fst) .snd
  right := .seq (.seq (.seq (.snd) .snd) .snd) .fst
  cloth := .seq (.seq (.seq (.snd) .snd) .snd) .snd

def store (r : Registers A s d n) : Code A (s.wire d n) :=
  .pair
    (.pair (.pair (r.grid) (.pair (r.point) (r.held))) (.pair
    (.pair (r.probe) (r.earlier)) (.pair (r.live) (r.saved)))) (.pair
    (.pair (r.main) (.pair (r.west) (r.old))) (.pair
    (.pair (r.baseR) (r.cache)) (.pair (r.right) (r.cloth))))

def pull (r : Registers A s d n) (f : Code B A) : Registers B s d n where
  grid := .seq f r.grid
  point := .seq f r.point
  held := .seq f r.held
  probe := .seq f r.probe
  earlier := .seq f r.earlier
  live := .seq f r.live
  saved := .seq f r.saved
  main := .seq f r.main
  west := .seq f r.west
  old := .seq f r.old
  baseR := .seq f r.baseR
  cache := .seq f r.cache
  right := .seq f r.right
  cloth := .seq f r.cloth

structure Reads (r : Registers A s d n) (g : Gauge K) (a : A K)
    (z : Fin d → K) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) (l : Spool s n K) : Prop where
  grid : Ref g r.grid a (z)
  point : Ref g r.point a (x)
  held : Ref g r.held a (l.held)
  probe : Ref g r.probe a (v)
  earlier : Ref g r.earlier a (l.u)
  live : Ref g r.live a (R*v)
  saved : Ref g r.saved a (R*l.u)
  main : Ref g r.main a (l.U)
  west : Ref g r.west a (l.W)
  old : Ref g r.old a (l.old)
  baseR : Ref g r.baseR a (l.R₀)
  cache : Ref g r.cache a (Cup.pack s.Y s.e L C)
  right : Ref g r.right a (Cup.packRight s.r R)
  cloth : Ref g r.cloth a (l.cloth)

variable {r : Registers A s d n}

theorem opened (g : Gauge K) (z : Fin d → K) (x : Fin m → K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : EntryTable m p K) (v : Probe p K) (l : Spool s n K) :
    Reads (access s d n) g (pack s z x L C R v l) z x L C R v l := by
  constructor <;> exact ⟨rfl,le_rfl,le_rfl⟩

theorem Reads.pull (hr : Reads r g a z x L C R v l) {f : Code B A}
    (hf : Ref g f b a) :
    Reads (r.pull f) g b z x L C R v l :=
  ⟨hf.seq hr.grid,
    hf.seq hr.point,
    hf.seq hr.held,
    hf.seq hr.probe,
    hf.seq hr.earlier,
    hf.seq hr.live,
    hf.seq hr.saved,
    hf.seq hr.main,
    hf.seq hr.west,
    hf.seq hr.old,
    hf.seq hr.baseR,
    hf.seq hr.cache,
    hf.seq hr.right,
    hf.seq hr.cloth⟩

theorem Reads.stored (hr : Reads r g a z x L C R v l) :
    Ref g r.store a (pack s z x L C R v l) :=
  Ref.pair
    (Ref.pair (Ref.pair (hr.grid) (Ref.pair (hr.point) (hr.held))) (Ref.pair
    (Ref.pair (hr.probe) (hr.earlier)) (Ref.pair (hr.live) (hr.saved)))) (Ref.pair
    (Ref.pair (hr.main) (Ref.pair (hr.west) (hr.old))) (Ref.pair
    (Ref.pair (hr.baseR) (hr.cache)) (Ref.pair (hr.right) (hr.cloth))))

end Registers
end Rank2.Forest.Epoch
