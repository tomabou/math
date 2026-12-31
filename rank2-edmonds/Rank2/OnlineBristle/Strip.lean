import Rank2.OnlineBristle.Table
import Rank2.OnlineBristle.Projection
import Rank2.OnlineShelf.Poll
import Rank2.OnlineDelay.Execution

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t : ℕ} {Y : Memory m p} {q : Meso.Delay.Handler m n p a}
    {R : Vector (Thin.Choice (Line m)) m} {r : Bristle.Index Y}
open scoped Classical

@[macro_inline] def viewAt (R : Vector (Thin.Choice (Line m)) m) (j : Ref Y) :=
  R.get j.root

theorem viewAt_eq (R : Vector (Thin.Choice (Line m)) m) (j : Ref Y) :
    viewAt R j = indices Y R j.idx := by
  rw [viewAt,j.ok,indices]
  rfl

def pairAt (D : Sheet m) (e : Thin.Choice (Line m)) (i : Line e.1) :=
  if i.2 = 0 then e.2 i.1 else representative D (e.2 i.1)

theorem pairAt_eq (v : Layout Y) (r : Bristle.Index Y) (j : Ref Y) :
    pairAt v.physical (r j.idx) = OnlineShelf.columns Y r j.idx := by
  funext i
  simp only [pairAt,OnlineShelf.columns,representative_eq v.valid]

@[macro_inline] def extract (d : OnlineDelay.Access q c t) (D : Sheet m)
    (b : ℕ) (σ : Fin b → Fin m) (e : Thin.Choice (Line m)) :
    EC (q.part (4*b) _ _ (Internal.Bundle.atLine σ) (pairAt D e)) c t :=
  d.part (4*b) _ _ (by change 3 ≤ 32;decide) (by change 3 ≤ 32;decide)
    (Internal.Bundle.atLine σ) (pairAt D e)

@[macro_inline] def strip (d : OnlineDelay.Access q c t) (v : Layout Y)
    (R : Vector (Thin.Choice (Line m)) m) (j : Ref Y) :
    EC (OnlineShelf.fetch q (indices Y R) (some j.idx)) c t := by
  let f := v.road j
  let σ := fun i : Fin (count (Y.forest.set j.idx)) => f.point ⟨i.val,by change i.val < (v.road j).size; rw [(v.fits j).card]; exact i.isLt⟩
  have he : σ = (Component.points (Y.forest.set j.idx) : Fin _ → _) := by
    funext i
    exact ((v.fits j).atIndex (Fin.cast (v.fits j).card.symm i)).trans (by simp)
  rw [OnlineShelf.fetch,←pairAt_eq v _ j,←he]
  let e := viewAt R j
  have h := extract d v.physical f.size f.point e
  have hh : ∀ s (hs : s = count (Y.forest.set j.idx)) (z : Fin s → Fin m)
      (g : Thin.Choice (Line m)),
      EC (q.part (4*s) _ _ (Internal.Bundle.atLine z) (pairAt v.physical g)) c t →
      EC (q.part (4*count (Y.forest.set j.idx)) _ _
        (Internal.Bundle.atLine (fun i => z (Fin.cast hs.symm i))) (pairAt v.physical g)) c t := by
    rintro _ rfl z g h
    exact h
  have hu := hh f.size (v.fits j).card f.point e h
  exact Eq.mp (congrArg (fun g => EC (q.part (4*count (Y.forest.set j.idx)) _ _
    (Internal.Bundle.atLine σ) (pairAt v.physical g)) c t) (viewAt_eq R j)) hu

end Rank2.OnlineBristle

