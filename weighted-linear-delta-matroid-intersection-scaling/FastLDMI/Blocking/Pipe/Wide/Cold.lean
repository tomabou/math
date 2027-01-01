import FastLDMI.Blocking.Pipe.Wide.Entry

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

namespace Feed
variable (v : Feed u bal live k) (a : Covers x d k c t)
include v a

theorem refreshed :
    Wall.height (fresh x bal u).value 0 ∧
    (∀ j ∈ u.ids, (fresh x bal u).value.base j = u.raw j) ∧
    ∀ j i, Wall.cell (standard bal) (fresh x bal u).value j i =
      if j ∈ u.ids then u.raw j i else Wall.cell (standard bal) u.cache j i := by
  obtain ⟨_,h,b⟩ := Wall.fresh_spec (z:=0) a.column (positive_capacity bal)
    bal.positive (standard bal) u.table u.lens u.ids u.cache v.rank
  exact ⟨h v.diagonal,b⟩

theorem shallow (i : Index d) : ((data x bal u).value.terms i).length ≤ 0 :=
  Wall.expose_height (v.refreshed a).1 _ _

theorem good : (source x bal u).Good u.avail u.sources live := by
  refine ⟨v.reach,?_⟩
  intro j e i b g
  refine (Wall.expose_cell (standard bal) (fresh x bal u).value j i).trans ?_
  rw [(v.refreshed a).2.2]
  split
  · rfl
  next y => exact v.kept j e y i b g

theorem price : (source x bal u).Price t k 0 :=
  priced a v.rank (v.shallow a)

theorem accurate :
    Scalar.accurate u.raw (live \ u.sources) d.side 0 (data x bal u).value := by
  refine ⟨fun i _ => v.shallow a i,?_⟩
  intro j p i q b
  apply (v.good a).diagonal j (sdiff_subset_sdiff v.reach.2.1 Subset.rfl p)
    i (mem_sdiff.mp q).1
  apply Fin.ext
  exact ((standard bal).band i).symm.trans (b.trans ((standard bal).band j))

end Feed


end
end FastLDMI.Blocking.Tree.Tier.Wide
