import Rank2.UniformForest.InspectKeys
import Rank2.Forest.LaneStart
import Rank2.OnlineCache.Lookups

/-! A basis stream accompanies a type of pivot rows. The compiler
uses only the concrete enumerator and its pointwise address map. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}


structure Source (e : I → J) where
  finite : Fintype I
  key : Address I
  list : @Listing I key
  charge : @Listing.fee I key list ≤ 32
  point : I → J
  valid : point = e

@[macro_inline] def current {s : Lane m p} (v : Inspect.Background s)
    (k : Inspect.Keys s.I) : Source s.e :=
  ⟨v.finite,k.key,k.list,k.cost,v.columns.value,funext v.columns.correct⟩

@[macro_inline] def later {s : Lane m p} (k : Inspect.Keys s.J)
    (q : Fintype s.J) (f : s.J → Fin p) (hf : ∀ j, f j = s.r j) :
    Source s.r :=
  ⟨q,k.key,k.list,k.cost,f,funext hf⟩

open Forest.Epoch.Start

@[macro_inline] def first {Y : Berth m p} (r : EntranceLog n Y) :
    Source (lane r).r :=
  let key : Address (Fin 0) := inferInstance
  ⟨(inferInstance : Fintype (Fin 0)),key,(inferInstance : Listing (Fin 0)),
    (show 1 ≤ 32 by decide),Fin.elim0,rfl⟩

@[macro_inline] def cover {Y : Berth m p} (r : EntranceLog n Y) :
    Cover (lane r).cover :=
  Cover.plain r.home.state (I:=Fin 0) Fin.elim0

end Rank2.OnlineCache
