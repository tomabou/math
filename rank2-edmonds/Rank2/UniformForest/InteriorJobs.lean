import Rank2.UniformForest.InteriorLong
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
variable {l : Layout Y} {o : Report Y} {s : Pointers Y.forest.active p}
    {X : Code A (Point m)}


namespace Items

@[macro_inline] def jobs (u : Lists l o) (v : Book o) (pin : Pins s)
    (hd : 15 ≤ d) (z : EC Z c t) (x : EC X c t) (hc : 65536+4*t ≤ c)
    (ha : t+2*levels m+48 ≤ c) : Travel.Jobs ((v.view A).wire A) m p c 34 :=
  short (v.long.sealedView A).wire u v hd z x hc ++ long u x v.long pin ha

theorem jobs_view (u : Lists l o) (v : Book o) (pin : Pins s)
    (hd : 15 ≤ d) (z : EC Z c t) (x : EC X c t) (hc : 65536+4*t ≤ c)
    (ha : t+2*levels m+48 ≤ c) :
    Travel.Jobs.view (jobs u v pin hd z x hc ha) =
      (v.view A).jobs s hd Z X := by
  unfold Travel.Jobs.view jobs
  refine Eq.trans (List.map_append (f:=Travel.Item.view) ..) ?_
  exact congrArg₂ HAppend.hAppend
    (short_view (v.long.sealedView A).wire u v hd z x hc) (long_view u x v.long pin ha)

end Items

end Rank2.UniformForest.Interior
