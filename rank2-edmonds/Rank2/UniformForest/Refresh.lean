import Rank2.UniformForest.Columns
import Rank2.UniformForest.Saved

/-! Refresh the distinguished columns from physical headers and the
lists of exposed columns. The logical parent graph is used in proofs only. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest Fast Expansion
namespace Activation
variable {A B : Wire} {c d : ℕ}
    {e : Fin n → Fin p} {z : Code A (Point d)}
    {r : Code A (Mat (Line m) (Fin n))} {V : Code A (Mat (Fin p) Unit)}
    {f : Bank A (Line m) (Line m)} {uV : Bank A (Line m) Unit}
    {W : Code A (Point n)} {Y : Code A Scalar}
    {s : Separate d (m*2) n} {q : Avoid d (m*4) 2}

structure Feeds (z : Code A (Point d)) (e : Fin n → Fin p)
    (r : Code A (Mat (Line m) (Fin n))) (V : Code A (Mat (Fin p) Unit))
    (uV : Bank A (Line m) Unit) (f : Bank A (Line m) (Line m))
    (s : Separate d (m*2) n) (q : Avoid d (m*4) 2) (c b : ℕ) where
  alphabet : EC z c b
  map : Fin n → Fin p
  spec : ∀ i, map i = e i
  panel : EC r c b
  probe : EC V c b
  live : ∀ i j, EC (uV i j) c b
  core : ∀ i j, EC (f i j) c b
  apart : EC s c 32
  avoid : EC q c 512
  floor : 2*b+64 ≤ c

namespace Feeds
variable {M : Memory m p} {D : Sheet m}
@[macro_inline] def touch (F : Feeds z e r V uV f s q c b)
    (hd : Describes D M) : EC (align M z r uV f q) c (b+526) := by
  have hc := F.floor
  unfold align
  rw [← funext hd.parent]
  apply moveRun (b:=b+2) _ (by emit_ec [F.alphabet])
  · intro i j
    emit_ec [F.core]
  · intro i j
    emit_ec [F.live]
  · intro i j
    emit_ec [F.panel]
  · exact F.avoid
  · omega

@[macro_inline] def update (F : Feeds z e r V uV f s q c b)
    (hd : Describes D M) : EC (refresh M z e r V uV f s q) c (3*b+580) := by
  have hc := F.floor
  unfold refresh
  rw [← funext F.spec]
  apply EC.up
  apply (split F.alphabet F.panel F.apart (by omega)).keep
  apply (F.touch hd).keep
  apply ready (b:=b+4) F.map
  · emit_ec [F.panel]
  · emit_ec [F.probe]
  · intro i j
    emit_ec [F.live]
  · emit_ec
  · emit_ec
  · omega
  · omega

end Feeds
end Activation
end Rank2.UniformForest
