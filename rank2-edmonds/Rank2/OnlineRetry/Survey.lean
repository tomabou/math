import Rank2.OnlineRetry.ReadPair

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}


variable {X : Code A (Point m)} {H₀ : Retry.Deck m Y.nodes}

@[macro_inline] def surveyOne (f : Runner E c) (e : OnlinePile.Accessor D c t)
    (l : Layout Y) (x : EC X c t) (W : Support m) (hw : W = H₀.scope)
    (ht : 8 ≤ t) (hc : 4100+4*t ≤ c) :
    FF' (Retry.survey Y.forest Board.live E D H₀ X) (record Y) c (20000*(m+1)+2*t) := by
  rw [Retry.survey,←hw]
  have h := (described W).val
  let q := e.openAt W (by omega)
  let a := (q.before (Both (Point m) (Both (Mat (Line m) (Line (count W)))
    (Both (Mat (Line m) (Line (count W))) (Mat (Line (count W)) (Palette.East m (Channel p))))))).mono le_rfl (show t+2+2 ≤ t+2+4 by omega)
  let b := landedAt q h (by omega)
  have ha := readLog W Board.live (q:=(D.openAt W |>.pull .fst).base)
      (r:=(D.openAt W).landed.base) ⟨a.base,by omega⟩ ⟨b.base,by omega⟩ (by omega)
      (by omega) l
  refine (FF'.charge (describe W) (b:=128*m+256) ⟨(described W).work, Nat.eq_zero_of_le_zero (described W).peak⟩
    (FF'.keep (e.showAt.access h)
    (FF'.keep (q.moveAt h (EC.fst.seq x) f (by omega))
      (ha.bind (b':=4) ?_)))).pad (by omega)
  intro v
  exact FF'.send v (EC.fst.seq EC.fst)

end Rank2.OnlineRetry

