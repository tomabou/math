import Rank2.UniformForest.InteriorRead
import Rank2.UniformForest.InteriorFixed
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

noncomputable def target (X : Code A (Point m)) (v : Crate o) (j : Participant o) :
    Code (Both A (v.sealedView A).wire) (Point m) :=
  Inner.endpoint (Component.points_cover (Y.forest.set j.val.idx))
    (.seq .fst X) (.seq .snd ((v.sealedView A).record (which j)).2)

@[macro_inline] def aim (u : Lists l o) (v : Crate o) (x : EC X c t)
    (j : Participant o) (hc : t+2*levels m+48 ≤ c) : EC (target X v j) c 34 := by
  let F := fun k (σ : Fin k ↪ Fin m) (e : Covers σ (Y.forest.set j.val.idx)) =>
    ∀ S : Guard (Code (Both A (v.sealedView A).wire) (Point k)),
    EC S.spec c (1+(2*levels m+1)+1) →
    EC (Inner.endpoint e (.seq .fst X) S.spec) c 32
  apply EC.pad
  apply Guard.call (P:=fun S =>
    EC S c (1+(2*levels m+1)+1) → EC (Inner.endpoint (Component.points_cover
      (Y.forest.set j.val.idx)) (.seq .fst X) S) c 32)
    (Eq.mp (adapt (l.fits j.val) F) (fun _ y =>
      Trail.Fixed.endpoint (l.fits j.val) (l.area j.val)
        (funext (l.contains j.val)) (EC.fst.seq x) y (by omega)))
  · exact EC.snd.seq (v.read u A c j)
  · decide

namespace Guarded
variable (z : Guard (Memory m p)) (w : Guard (Code A (Point m)))
    (l : Layout z.spec) (o : Report z.spec)
    (u : Lists l o) (v : Crate o) (x : EC w.spec c t)
    (j : Participant o) (hc : t+2*levels m+48 ≤ c)

set_option maxHeartbeats 350000 in
@[noinline,nospecialize] def compute (h : K → ℕ)
    (y : Online.Storage (Both A (v.sealedView A).wire) K) :=
  (aim u v x j hc).run h y

@[noinline,nospecialize] def point : EC (target w.spec v j) c 34 where
  run h y := compute z w l o u v x j hc h y
  ok := (aim u v x j hc).ok
  same := (aim u v x j hc).same

end Guarded

@[macro_inline] def point (u : Lists l o) (v : Crate o) (x : EC X c t)
    (j : Participant o) (hc : t+2*levels m+48 ≤ c) : EC (target X v j) c 34 :=
  Guard.call (P:=fun Y : Memory m p =>
    ∀ l : Layout Y, ∀ o : Report Y, Lists l o → ∀ v : Crate o, EC X c t →
      ∀ j : Participant o, t+2*levels m+48 ≤ c → EC (target X v j) c 34)
    (fun z => Guard.call (P:=fun X : Code A (Point m) =>
      ∀ l : Layout z.spec, ∀ o : Report z.spec, Lists l o → ∀ v : Crate o, EC X c t →
      ∀ j : Participant o, t+2*levels m+48 ≤ c → EC (target X v j) c 34)
      (Guarded.point z) X) Y l o u v x j hc

end Items
end Rank2.UniformForest.Interior
