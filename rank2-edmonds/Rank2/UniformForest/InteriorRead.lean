import Rank2.UniformForest.InteriorBook
import Rank2.UniformForest.BalancedLoad
import Rank2.UniformForest.InteriorPayload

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
variable {l : Layout Y} {o : Report Y}

namespace Crate

@[macro_inline] def record (v : Crate o) (j : Participant o) :
    Proofs o (which j) :=
  v.get j (belongs (Inner.key Y.forest) _)

theorem record_eq (v : Crate o) (A : Wire) (j : Participant o) :
    v.record j = ((v.sealedView A).record (which j)).1 := by
  rw [sealedView_eq]
  exact v.correct A (Deltas o) j _

@[macro_inline] def read (ls : Lists l o) (v : Crate o) (A : Wire) (c : ℕ)
    (j : Participant o) :
    EC (((v.sealedView A).record (which j)).2) c (2*levels m+1) := by
  rw [sealedView_eq]
  exact Balanced.readRun (A:=A) (V:=Deltas o) (plan ls) v j
    (belongs (Inner.key Y.forest) _) (length o)

theorem component (_ls : Lists l o) (j : Participant o) :
    (l.road j.val).size = Inner.size Y.forest (which j).val :=
  (l.fits j.val).card

end Crate
end Rank2.UniformForest.Interior
