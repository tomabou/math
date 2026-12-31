import Rank2.OnlineRename.Index
import Rank2.UniformForest.InspectFiles

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRename
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest OnlineFrame OnlineStrips
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {s : Lane m p} {Y : Memory m p}
    {e : I → Line m} {r : Registers A s d n} {W : Support m}
    {key : Address I}

open UniformForest.Inspect

@[macro_inline] def populate [Fintype I] {z : Code A (Mat I J)}
    (u : EC z c a) (hc : a+2 ≤ c) {k : ℕ} (n : ℕ) (h : n = k) (q : Fin k ≃ I) :
    EC (Rename.copy q z) c (a+8) := by
  subst k
  refine (EC.tab (fun i => u.atIdx (q i) (by omega)) ?_).mono le_rfl ?_
  all_goals rw [Auto.feeFin]; omega

@[macro_inline] def copy [Fintype I] {z : Code A (Mat I J)} (v : Indexed I key)
    (u : EC z c a) (hc : a+2 ≤ c) :
    EC (Rename.copy (@Rename.order I _ key) z) c (a+8) := by
  rw [← (indexOrder v).2]
  exact populate u hc v.numbering.size (size v) (indexOrder v).val

@[macro_inline] def cache {D F : Finset (Line m)} (h : D = F)
    {q : Code A (Rename.Pair n D)} (u : EC q c a) :
    EC (Rename.cache h q) c a := by
  subst F;exact u

@[macro_inline] def right {D F : Finset (Fin p)} (h : D = F)
    {q : Code A (Rename.Right m D)} (u : EC q c a) :
    EC (Rename.right h q) c a := by
  subst F;exact u

@[macro_inline] def files (i : Indexed s.I s.keyI) (j : Indexed s.J s.keyJ)
    (u : Files r c a) (hc : a+2 ≤ c) :
    Files (Rename.registers r) c (a+8) where
  grid := u.grid.pad (Nat.le_add_right ..)
  point := u.point.pad (Nat.le_add_right ..)
  held := u.held.pad (Nat.le_add_right ..)
  probe := u.probe.pad (Nat.le_add_right ..)
  earlier := u.earlier.pad (Nat.le_add_right ..)
  live := u.live.pad (Nat.le_add_right ..)
  saved := u.saved.pad (Nat.le_add_right ..)
  main := copy i u.main hc
  west := copy j u.west hc
  old := u.old.pad (Nat.le_add_right ..)
  baseR := u.baseR.pad (Nat.le_add_right ..)
  cache := (cache (Rename.main s.Y (Rename.order s.I) s.e) u.cache).pad (Nat.le_add_right ..)
  right := (right (Rename.cols (Rename.order s.J) s.r) u.right).pad (Nat.le_add_right ..)
  cloth := u.cloth.pad (Nat.le_add_right ..)

end Rank2.OnlineRename

