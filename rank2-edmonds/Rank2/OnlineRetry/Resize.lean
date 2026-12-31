import Rank2.OnlineRetry.History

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


open Travel (Rules Jobs Item)

@[macro_inline] def increase (hc : c ≤ N) (ht : b ≤ t) (x : Item A m p c b) : Item A m p N t :=
  ⟨x.source,⟨x.payload.mask,x.payload.correct,x.payload.sites,x.payload.once,x.payload.listed,
    x.payload.rules,x.payload.valid,x.payload.point.mono hc ht⟩⟩

def resize (hc : c ≤ N) (ht : b ≤ t) (j : Jobs A m p c b) : OnlinePile.Parcel (Jobs A m p N t) :=
  each (increase hc ht) 128 j

theorem resize_ok (hc : c ≤ N) (ht : b ≤ t) (j : Jobs A m p c b)
    (h : Circuit.Job.volume (Jobs.view j) ≤ 25548*m) :
    Jobs.view (resize hc ht j).val = Jobs.view j ∧ (resize hc ht j).work ≤ 4100000*m+16 := by
  simp only [resize,(each_ok _ _ _).1,(each_ok _ _ _).2]
  constructor
  · rw [Jobs.view,Jobs.view,List.map_map];rfl
  have := OnlinePile.lengths j
  omega

end Rank2.OnlineRetry

