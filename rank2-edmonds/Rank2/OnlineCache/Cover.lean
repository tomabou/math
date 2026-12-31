import Rank2.OnlineCache.Project

/-! Physical sorted real frame labels and random-access stored cells
are all the inspection stage needs from the supplemental strips. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Space

variable [Fintype I] {e : I → Line m}

structure Stamp (s : Curtain Y e) (r : Ref Y) where
  order : Queue.Stream (Frame.RealSlot (s.panels r.idx).labels)
  sorted : order.Sorted (fun t => columnKey (e t.val))
  value : Frame.RealSlot (s.panels r.idx).labels → Line m
  correct : ∀ i, value i = Frame.pos (s.panels r.idx).labels i

structure Cover (s : Curtain Y e) where
  stamp : ∀ r : Ref Y, Stamp s r
  cell : ∀ (r : Ref Y) (i j : Line m), EC (s.cells (some r.idx) i j) 64 16

namespace Cover
variable {s : Curtain Y e}

@[macro_inline] def plain (Y : Memory m p) (e : I → Line m) :
    Cover (Curtain.plain Y e) where
  stamp _ := {
    order := ⟨0,Fin.elim0⟩
    sorted := by
      constructor
      · intro i
        exact Fin.elim0 i
      intro i
      exact (Bool.false_ne_true i.property).elim
    value i := (Bool.false_ne_true i.property).elim
    correct i := (Bool.false_ne_true i.property).elim }
  cell _ _ _ := (EC.lit false).mono le_rfl (by decide)

variable {v : Code A s.wire} {y : Code A (Forecast.Rows m)}

@[macro_inline] def panels (z : Layout Y) (u : Cover s)
    (hv : EC v c b) (hy : EC y c a) (hc : b+a+64 ≤ c)
    (S : Finset Y.nodes) :
    Panels Y S (Canvas.shelves s.panels (s.view v) y) c (b+32) := by
  intro r _
  let t := u.stamp r
  refine ⟨t.order,t.sorted,t.value,t.correct,?_⟩
  intro i j
  change EC (Forecast.project Y.cover (s.view v (some r.idx)) y i
    (Frame.pos (s.panels r.idx).labels j)) c _
  change Frame.RealSlot (s.panels r.idx).labels at j
  rw [← t.correct j]
  let g : EC (v.seq .snd) c (b+1+1) := hv.seq EC.snd
  let read := fun i j => g.seq ((u.cell r i j).mono (show 64 ≤ c by omega) le_rfl)
  exact (OnlineBristle.projectEC z.physical z.valid
    (q:=s.view v (some r.idx)) read hy (by omega) i (t.value j)).mono
    le_rfl (by omega)

end Cover
end Rank2.OnlineCache
