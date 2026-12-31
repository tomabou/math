import Rank2.UniformForest.InteriorPayload
import Rank2.UniformForest.InteriorPorts
import Rank2.UniformForest.InteriorBook
import Rank2.OnlineMicro.Job

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}


open Queue Travel
namespace Items

variable {l : Layout Y} {o : Report Y}
    {X : Code A (Point m)} {V : Wire}

@[macro_inline] def pull (V : Wire) (v : Item A m p c 32) : Item (Both A V) m p c 34 :=
  ofPayload (job:=Job.pull .fst v.view)
    ⟨v.payload.mask,v.payload.correct,v.payload.sites,v.payload.once,v.payload.listed,
      v.payload.rules,v.payload.valid,EC.fst.seq v.payload.point⟩

theorem pull_view (V : Wire) (v : Item A m p c 32) :
    (pull V v).view = Job.pull .fst v.view := ofPayload_view _

@[macro_inline] def short (V : Wire) (ls : Lists l o) (q : Book o)
    (hd : 15 ≤ d) (z : EC Z c t) (x : EC X c t) (hc : 65536+4*t ≤ c) :
    Travel.Jobs (Both A V) m p c 34 :=
  ls.requests.map fun i => pull V (OnlineMicro.job hd z x
    (Lists.item o.exterior q.short i) hc)

theorem short_view (V : Wire) (ls : Lists l o) (q : Book o)
    (hd : 15 ≤ d) (z : EC Z c t) (x : EC X c t) (hc : 65536+4*t ≤ c) :
    Travel.Jobs.view (short V ls q hd z x hc) =
      Job.copy .fst (q.short.answer.jobs hd Z X) := by
  rw [Travel.Jobs.view,short,Job.copy,Ballot.Answers.jobs,←ls.ports_eq,
    List.map_map,List.map_map,List.map_map]
  refine List.map_congr_left ?_
  intro i _
  simp only [Function.comp_apply,pull_view,OnlineMicro.job_view,Lists.item_eq]

end Items
end Rank2.UniformForest.Interior
