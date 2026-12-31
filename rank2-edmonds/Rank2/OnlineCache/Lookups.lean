import Rank2.OnlineCache.Cover

/-! Inspection only needs the two pivot reads and the supplemental
strips. No per-query membership tests on the logical sets occur. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}


variable {s : Lane m p} {r : Registers A s d n} {j : Design m n p}

@[macro_inline] def fresh (z : Queue.Layout s.Y) (v : Inspect.Background s)
    (u : Cover s.cover) (x : Inspect.Files r c b) (hc : 2*b+128 ≤ c) :
    Inspect.LookupFresh r j c (b+128) := by
  -- Leave the logical pullback in erased type indices. Binding it as a local
  -- before elaborating the projections retains a noncomputable register.
  let p := x.pull (EC.fst (B:=Forecast.Rows m))
  let q := v.columns
  constructor
  · intro i k
    exact (projected z q.value q.correct (v:=Code.seq
      ((r.pull (Code.fst (B:=Forecast.Rows m))).cache) .fst)
      (p.cache.seq EC.fst) EC.snd (by omega) i k).mono le_rfl (by omega)
  · intro i k
    exact (projected z q.value q.correct (v:=Code.seq
      ((r.pull (Code.fst (B:=Forecast.Rows m))).cache) .snd)
      (p.cache.seq EC.snd) EC.snd (by omega) i k).mono le_rfl (by omega)
  · intro _ i hi
    let u' := u.panels z p.cloth EC.snd (by omega) (Ballot.targets s.Y j.limit) i hi
    exact ⟨u'.slots,u'.order,u'.value,u'.correct,
      fun i j => (u'.read i j).mono le_rfl (by omega)⟩

end Rank2.OnlineCache
