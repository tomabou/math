import Rank2.Forest.Crossing

/-! References shared by both sides of the boundary decision. The
post-movement reader is constructed using the updated factors and
the two updated probe images. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}

structure Link (A : Wire) (e : Departure s) (d n : ℕ) where
  old : Registers A s d n
  parcel : Code A (e.Parcel n)

namespace Link

variable {M : Crossing e d n K} {r : Link A e d n}

def pull (r : Link A e d n) (p : Code B A) : Link B e d n :=
  ⟨r.old.pull p,.seq p r.parcel⟩

def center (r : Link A e d n) : Code A (Point m) := .seq r.parcel .fst
def factor (r : Link A e d n) : Code A (Change m n p e.size) := .seq (.seq r.parcel .snd) .fst
def held (r : Link A e d n) : Code A (Held m n p (s.delay+e.size)) :=
  .seq (.seq (.seq r.parcel .snd) .snd) .fst
def images (r : Link A e d n) : Code A (Rebuild.Images m) :=
  .seq (.seq (.seq r.parcel .snd) .snd) .snd
def live (r : Link A e d n) : Code A (Mat (Line m) Unit) := .seq r.images .fst
def former (r : Link A e d n) : Code A (Mat (Line m) Unit) := .seq r.images .snd

structure Reads (r : Link A e d n) (g : Gauge K) (a : A K) (M : Crossing e d n K) : Prop where
  old : r.old.Reads g a M.z M.x M.L M.C M.R M.v M.spool
  parcel : Ref g r.parcel a M.parcel

theorem Reads.pull (hr : Reads r g a M) {q : Code B A} (hq : Ref g q b a) :
    Reads (r.pull q) g b M := ⟨hr.old.pull hq,hq.seq hr.parcel⟩

theorem Reads.center (hr : Reads r g a M) : Ref g r.center a M.y := hr.parcel.left

theorem Reads.factor (hr : Reads r g a M) : Ref g r.factor a M.factor := hr.parcel.right.left

theorem Reads.held (hr : Reads r g a M) : Ref g r.held a M.held := hr.parcel.right.right.left

theorem Reads.images (hr : Reads r g a M) :
    Ref g r.images a (M.right*M.v,M.right*M.earlier) := hr.parcel.right.right.right

theorem Reads.live (hr : Reads r g a M) : Ref g r.live a (M.right*M.v) := hr.images.left

theorem Reads.former (hr : Reads r g a M) : Ref g r.former a (M.right*M.earlier) :=
  hr.images.right

def task (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) : Rebuild.Task A d m p :=
  ⟨r.old.grid,r.old.probe,r.live,(f.device j _ he).depot.pull
    (.pair r.held (.pair r.center r.images))⟩

theorem Reads.opened (hr : Reads r g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) :
    Rebuild.Open (r.task f j he) g a c (f.charge j) (f.front j h) (f.costAt j)
      M.z M.y M.mid M.right M.v M.earlier := by
  have hp := hc.profile
  have ht := f.table_front j h
  have hw := (f.h_table j h).trans ht
  have hd := (hc.service he).depot M.y M.v M.earlier
    (hp.point.mono (hp.bound.trans (f.h_table j h))) hc.live hc.former
  have hx := hd.pull (hr.held.pair (hr.center.pair hr.images)).meets
  exact ⟨hp.alphabet,hr.old.grid.meets,hr.old.probe.meets,hr.live.meets,
    hx.weaken (f.charge_high j) (f.read_front ..),j.right,f.fee j,
    hp.low.trans hw,hp.cover.trans hw,hp.dense.right.mono hw,
    fun _ hv => (hp.image f j hv).mono ht⟩

end Link
end Rank2.Forest.Epoch
