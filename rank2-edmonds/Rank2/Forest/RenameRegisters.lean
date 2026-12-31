import Rank2.Forest.RenameLane
import Rank2.Forest.RenameCache

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.Forest.Epoch.Rename
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K I J H : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {A B : Wire} {g : Gauge K}
    {Y : Memory m p} {E : Support m} {e : I → Line m}
    {x : A K} {z : Fin d → K} {a : Fin m → K} {v : Probe p K}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {l : Spool s n K}


variable [Fintype I] [Fintype J]

/-- Each component read or written by the table constructor is a row handle. -/
def copy (q : J ≃ I) (a : Code A (Mat I H)) : Code A (Mat J H) :=
  .tab fun i => a.atIdx (q i)

theorem copy_ok (q : J ≃ I) {a : Code A (Mat I H)} {V : Matrix I H K} (hv : Ref g a x V) :
    Meets ((copy q a).run (height g) x) (V.submatrix q id) (Fintype.card J * 4) 0 :=
  Code.tab_meets (w:=2) (fun i => atIdx_meets (q i) hv.meets)

def registers (r : Registers A s d n) : Registers A (lane s) d n where
  grid := r.grid
  point := r.point
  held := r.held
  probe := r.probe
  earlier := r.earlier
  live := r.live
  saved := r.saved
  main := copy (order s.I) r.main
  west := copy (order s.J) r.west
  old := r.old
  baseR := r.baseR
  cache := cache (main s.Y (order s.I) s.e) r.cache
  right := right (cols (order s.J) s.r) r.right
  cloth := r.cloth

theorem saved {r : Registers A s d n} (hr : r.Reads g x z a L C R v l)
    (hI : Fintype.card s.I ≤ width m) (hJ : Fintype.card s.J ≤ width m) :
    Meets ((registers r).store.run (height g) x) (pack (lane s) z a L C R v (spool l))
      (100*width m) 0 := by
  have hc := cache_ok (L:=L) (C:=C) (main s.Y (order s.I) s.e) hr.cache
  have hw := right_ok (R:=R) (cols (order s.J) s.r) hr.right
  have hu := copy_ok (V:=l.U) (order s.I) hr.main
  have hv := copy_ok (V:=l.W) (order s.J) hr.west
  refine (pair_meets
    (Ref.pair (Ref.pair hr.grid (Ref.pair hr.point hr.held)) (Ref.pair
      (Ref.pair hr.probe hr.earlier) (Ref.pair hr.live hr.saved))).meets
    (pair_meets (pair_meets hu (pair_meets hv hr.old.meets))
      (Ref.pair (Ref.pair hr.baseR hc) (Ref.pair hw hr.cloth)).meets)).weaken ?_ le_rfl
  rw [Fintype.card_fin,Fintype.card_fin]
  omega

end Rank2.Forest.Epoch.Rename

