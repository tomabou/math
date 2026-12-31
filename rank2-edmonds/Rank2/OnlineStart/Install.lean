import Rank2.OnlineStart.Promotion
import Rank2.UniformForest.Construction
import Rank2.UniformForest.Primary

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineStart
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Circuit UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {Y : Memory m p} {D : Support m}
    {r : Road m} {l : Layout Y} {o : Queue.Ref Y}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {L : Bank A (Fin n) (Line m)} {Z : Bank A (Line m) (Fin p)}
    {x : Activation.Spots m p} {X : Pointers Y.forest.active p}

variable {G : Berth m p} {f : Code A (Forecast.Rows m)}

@[macro_inline] def install (a : Choice G.state)
    (v : Located (G.promote a.view).state) (x : Interior.Pins G.pins)
    (t : UniformForest.Reader q c b) (h : EC f c b)
    (hl : ∀ i j, EC (L i j) c b) (hc : 4*b+530 ≤ c) :
    FF' (let Y := (G.promote a.view).state
         (Y.teach q f).bind fun l =>
           let s : Sight A Y := ⟨l,f,q⟩
           (Archive.construct s).bind fun r =>
             (s.search L id (Forecast.project Y.cover L f)).bind fun u =>
               .label (⟨a.view,r,u⟩ : EntranceLog n G))
      Data.view c (Queue.charge m+1+(Ports.budget m+(24+2+1)+1)+1) := by
  refine (v.record t h (by omega) (by omega)).play.bind ?_
  intro z
  let chart : Chart (⟨z.view _,f,q⟩ : Sight A (G.promote a.view).state) c b := ⟨v.layout,z,rfl,t,h⟩
  refine (Ports.construct chart (by omega)).bind ?_
  intro w
  let he := OnlineBristle.projectEC v.layout.physical v.layout.valid hl h (by omega)
  refine (chart.primary (Ports.full m) hl he (by omega)).bind (b':=2) ?_
  intro u
  exact FF'.label (view:=Data.view) (⟨a,v,x,w,u⟩ : Data n G)

end Rank2.OnlineStart

