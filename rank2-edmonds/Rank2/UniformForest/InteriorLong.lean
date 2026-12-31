import Rank2.UniformForest.InteriorRead
import Rank2.UniformForest.InteriorAim
import Rank2.UniformForest.InteriorItems

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue

namespace Items
variable {l : Layout Y} {o : Report Y} {s : Pointers Y.forest.active p}
    {X : Code A (Point m)}

@[macro_inline] def block (u : Lists l o) (x : EC X c t) (v : Crate o) (pin : Pins s)
    (j : Participant o) (hc : t+2*levels m+48 ≤ c) :
    Travel.Item (Both A (v.sealedView A).wire) m p c 34 :=
  ofPayload (job:=(v.record j).job (Y.forest.tree j.val.idx)
    (Component.points_cover _) (pin.project j.val)
    (.seq .fst X) (.seq .snd (((v.sealedView A).record (which j)).2))) (by
      let z := Trail.Fixed.here (l.fits j.val) _ (Trail.trace_ok l j.val)
        (l.area j.val) (funext (l.contains j.val)) (v.record j) (pin.project j.val)
        ((EC.fst (B:=(v.sealedView A).wire)).seq x)
        ((EC.snd (A:=A)).seq (v.read u A c j)) (by omega)
      exact ⟨z.mask,z.correct,z.sites,z.once,z.listed,z.rules,z.valid,point u v x j hc⟩)

theorem block_view (u : Lists l o) (x : EC X c t) (v : Crate o) (pin : Pins s)
    (j : Participant o) (hc : t+2*levels m+48 ≤ c) :
    (block u x v pin j hc).view = (v.sealedView A).item (o.view.columns s) X (which j) := by
  rw [block,ofPayload_view,Crate.record_eq v A,pin.column_eq j]
  rfl

@[macro_inline] def long (u : Lists l o) (x : EC X c t) (v : Crate o) (pin : Pins s)
    (hc : t+2*levels m+48 ≤ c) :
    Travel.Jobs (Both A (v.sealedView A).wire) m p c 34 :=
  (Crate.plan u).stream.items.map fun j => block u x v pin j hc

theorem long_view (u : Lists l o) (x : EC X c t) (v : Crate o) (pin : Pins s)
    (hc : t+2*levels m+48 ≤ c) :
    Travel.Jobs.view (long u x v pin hc) = (v.sealedView A).jobs (o.view.columns s) X := by
  rw [Travel.Jobs.view,long,List.map_map]
  change _ = (order o).map _
  conv => rhs; rw [←(Crate.plan u).listed,List.map_map]
  exact List.map_congr_left fun j _ => block_view u x v pin j hc

end Items
end Rank2.UniformForest.Interior
