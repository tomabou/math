import Rank2.Forest.Scene

/-! Full table refresh, also used on the final stationary branch.
The matrix product tiling pays according to the excess trial size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

namespace Rates
variable (f : Rates) (j : Design m n p) {k t : ℕ}

def full (hk : k ≤ m) (ht : t ≤ j.block+k) :=
  match f.driver, j.chips with
  | some u, some v => u.service.materialize v.total m n p j.block k t
  | _, _ => (f.charges.materialize m n p j.block j.dense j.H j.left j.right j.pos j.room.narrow
    j.terms.epoch k hk t ht).choose

def fullW (k : ℕ) := applyW f.c j.block j.dense k
def fullH (h : ℕ) := f.readH j (f.tableH j h)

theorem full_ok {a : Held m n p t K} {L : Matrix (Fin n) (Line m) K}
    {C : Mid m K} {R : EntryTable m p K} (hk : k ≤ m) (ht : t ≤ j.block+k)
    (ha : Base g (f.tableH j h) a L C R) :
    Meets ((f.full j hk ht).run (height g) a) (L,C,R) (f.fullW j k) (f.fullH j h) := by
  unfold full
  split
  · rename_i u v _ _
    exact u.valid.materialize v.total m n p j.block j.dense j.H j.left j.right j.pos j.room.narrow
      v.fill k hk t ht K g (f.tableH j h) a L C R ha
  exact (f.charges.materialize m n p j.block j.dense j.H j.left j.right j.pos j.room.narrow
    j.terms.epoch k hk t ht).choose_spec K g (f.tableH j h) a L C R ha

end Rates

namespace Link

def dense (f : Rates) (j : Design m n p) (r : Link A e d n) (hb : s.delay ≤ j.block) :=
  r.held.seq (f.full j e.size_le (Nat.add_le_add_right hb _))

theorem dense_ok (hb : s.delay ≤ j.block) (hr : r.Reads g a M)
    (hc : M.Correct f j g c u h) :
    Meets ((dense f j r hb).run (height g) a) (M.left,M.mid,M.right)
      (f.fullW j e.size) (f.fullH j h) :=
  hr.held.use (f.full_ok j e.size_le (Nat.add_le_add_right hb _) hc.motion.base)

def repack (r : Link A e d n) (q : Code A (Tables n p m))
    (t : Code A (Expansion.Columns m p)) : Code A (Start.Input d m n p) :=
  .pair r.old.grid (.pair r.center (.pair q t))

theorem packed {q : Code A (Tables n p m)} {w : Code A (Expansion.Columns m p)}
    {t : Expansion.Columns m p K} {T : Berth m p} {v H : ℕ}
    (hr : r.Reads g a M)
    (hq : Meets (q.run (height g) a) (M.left,M.mid,M.right) v H)
    (hw : Ref g w a t)
    (hc : M.Correct f j g c u h)
    (ht : T.Paid e.flight.ledger g c M.mid M.right t)
    (hb : j.block ≤ s.spent + e.usage T.state) :
    Arrives g (Flow.send (.reset T) (repack r q w) : Flow A (Scene.wire d n)) a
      (fun t y => Scene.Passed f j g c u h M t y ∧ t = .reset T) v H := by
  have he := pair_meets hr.old.grid.meets (pair_meets hr.center.meets
    (pair_meets hq hw.meets))
  exact Arrives.send (he.weaken (by omega) (by omega)) ⟨Departure.exposed hc ht hb,rfl⟩

end Link
end Rank2.Forest.Epoch
