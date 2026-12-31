import Rank2.UniformForest.InteriorGenerate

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

@[macro_inline] def mass (j : Travel.Item A m p c b) :=
  1+j.payload.sites.length+weight j.payload.rules

theorem mass_eq (j : Travel.Item A m p c b) :
    mass j = 1+count j.view.sites + weight j.view.rules := by
  have hr : j.payload.sites.toFinset = Finset.univ.filter fun i => j.view.sites i := by
    ext i
    rw [List.mem_toFinset,Finset.mem_filter,j.payload.listed]
    exact (and_iff_right (Finset.mem_univ i)).symm
  rw [mass, j.payload.valid, count, ←hr, List.toFinset_card_of_nodup j.payload.once]
  rfl

@[macro_inline] def measure (x : Travel.Jobs A m p c b) := (x.map fun j => mass j).sum

theorem measure_eq (x : Travel.Jobs A m p c b) :
    measure x = Job.volume (Travel.Jobs.view x) := by
  rw [measure, Job.volume, Travel.Jobs.view, List.map_map]
  exact congrArg _ (List.map_congr_left (fun j _ => mass_eq j))

theorem cap (v : Book o) (hd : 15 ≤ d) :
    Job.volume ((v.view A).jobs s hd Z X) ≤ 25548*m := by
  rw [Visit.Book.jobs, Job.volume_append,Job.volume_copy]
  have hs := Ballot.Answers.volume (r := (v.view A).short) (hd := hd) (Z := Z) (X := X)
  have hl := Inner.Storage.volume (j := (v.view A).long) (f := o.view.columns s) (X := X)
  change _ ≤ 24236*o.view.volume at hl
  have ht : o.view.first.starts.card ≤ m := by simpa using Finset.card_le_univ o.view.first.starts
  have hb := (Finset.card_le_univ o.view.first.outside).trans (Y.cover.bound.trans (Charge.count_le _))
  have := o.view.valid_volume
  omega

end Items
end Rank2.UniformForest.Interior
