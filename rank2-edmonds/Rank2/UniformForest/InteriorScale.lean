import Rank2.UniformForest.InteriorPack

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


open UniformDense
open scoped Classical
namespace Lists

@[noinline] def one (x y : Bool) := x || y

@[macro_inline] def allJobs (l : Layout Y) (o : Report Y) :
    Catalog (which (U:=o.view.jobs)) (position Y _) :=
  tagged l (fun i => one (o.exterior.outside.get i).isSome (o.interior.chosen.get i))
    (by
      intro j
      rw [one, Bool.or_eq_true, o.interior.listed, Visit.jobs, Finset.mem_union]
      exact or_congr (by simp [Report.view,Reserve.vote,Vote.view,Reserve.positive]) Iff.rfl)

@[macro_inline] def volume (u : Lists l o) :=
  ((Crate.plan u).stream.items.map (fun j => (l.road j.val).size)).sum

theorem volume_eq (u : Lists l o) : volume u = o.view.volume := by
  have h := sum_serial (Inner.key Y.forest (U:=o.view.reply.chosen))
    (fun j => Inner.size Y.forest j.val)
  conv at h =>
    lhs
    change ((order o).map _).sum
    rw [← (Crate.plan u).listed, List.map_map]
  refine Eq.trans (congrArg List.sum (List.map_congr_left ?_)) (h.trans ?_)
  · intro j _
    exact (l.fits j.val).card
  · exact Finset.sum_attach _ _

abbrev tax (m : ℕ) := Catalog.charge m + 160*(m+1)

@[macro_inline] def scale (u : Lists l o) : Run ℕ :=
  let r := (allJobs l o).row
  ⟨24236*(u.first.road.size+r.val.road.size+volume u),
    r.work+160*(m+1),r.peak⟩

theorem paid_scale (u : Lists l o) :
    Post (scale u) (tax m) 0 (fun x => x = o.view.scale) := by
  have hb := (allJobs l o).built
  refine ⟨?_,Nat.add_le_add_right hb.work _,hb.peak⟩
  unfold scale
  dsimp only
  rw [u.first.size, (allJobs l o).row.val.size, Fintype.card_coe, Fintype.card_coe,
    u.volume_eq]
  rfl

end Lists
end Rank2.UniformForest.Interior
