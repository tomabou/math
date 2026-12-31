import Rank2.OnlinePack.Guide
import Rank2.OnlinePack.Landed
import Rank2.OnlinePack.Align
import Rank2.Forest.Fold

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Code OnlineAssets
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {q : Desk A m (Channel p) T s} {f : Code A (Point s)}
     {E : Engine d m (Channel p)} {Y : Tool m s (Channel p)} {Z : Code A (Point d)}

abbrev Script (m p : ℕ) (T : Type) := List (Test (Key m (Channel p) T))

variable {g g' : Code A (Point m)} {q' : Desk A m (Channel p) T s}
  {σ : Fin s ↪ Fin m} {l k' : Script m p T}

noncomputable def patch (E : Engine d m (Channel p)) (Z : Code A (Point d)) 
    (σ : Fin s ↪ Fin m) (u : ℕ) (q : Desk A m (Channel p) T s) (l : Script m p T)
    (q' : Desk A m (Channel p) T s) (k : Script m p T) :=
  Code.keep (Desk.align E Z u σ q l q' k) ((q.pull .fst).masked σ .snd)

noncomputable def blend (E : Engine d m (Channel p)) (Z : Code A (Point d))
    (σ : Fin s ↪ Fin m) (u : ℕ) (q : Desk A m (Channel p) T s) (l k : Script m p T)
    (g g' : Code A (Point m)) :=
  let G := E.jump s
  Code.keep (q.slide σ g G)
    (.keep ((q.pull .fst).slide σ (.seq .fst g') G)
      (patch E (.seq .fst (.seq .fst Z)) σ u
        (q.landed.pull .fst) l (q.pull .fst).landed k))

theorem blend_cost : AtLeast (blend E Z σ u q l k' g g') (m+u) := by
  refine AtLeast.weaken (AtLeast.keep (Station.slide_cost _ _ _ _) (AtLeast.keep
    (AtLeast.none _) (AtLeast.keep (Station.align_cost _ _ _ _ _ _ _ _)
    (AtLeast.none _)))) ?_
  omega

namespace Station

@[macro_inline] def write (e : Station q c t) (v : Station q' c t)
    (y : EC Z c b) (f : Runner E c) (σ : Fin s ↪ Fin m) (u : ℕ)
    (l k : Script m p T) (hc : 2*t+128 ≤ c) :
    EC (patch E Z σ u q l q' k) (c+1) (280+b+t) := by
  exact ((e.align v y f u σ l k (by omega)).keep
    (((e.before (Point s)).masked σ EC.snd (by omega)).mono (Nat.le_succ c) le_rfl)).up
      (by omega)

@[macro_inline] def mix (e : Station q c t) (y : EC Z c b) (f : Runner E c)
    (σ : Fin s ↪ Fin m) (u : ℕ) (l k : Script m p T) (x : EC g c r) (z : EC g' c v)
    (hc : 4096+2*t+r+v ≤ c) :
    EC (blend E Z σ u q l k g g') (c+1) (18000+3*t+b) := by
  let M := Landing m s (Channel p)
  have j := e.before M
  have f₁ := (e.move σ x (f.jump s) (by omega)).mono (Nat.le_succ _) le_rfl
  have f₂ := (j.move σ (EC.fst.seq z) (f.jump s) (by omega)).mono (Nat.le_succ _) le_rfl
  have f₃ := ((e.landed (by omega)).before M).write
    ((j.landed (by omega)).mono le_rfl (show (t+2)+4 ≤ (t+4)+2 by omega))
    (EC.fst.seq (EC.fst.seq y)) f σ u l k (by omega)
  exact (f₁.keep (f₂.keep f₃)).up (by omega)

end Station

end Rank2.OnlinePack

