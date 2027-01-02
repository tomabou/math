import NR15.Ride.Consume
import NR15.Split.Settled
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks


variable {c : Fin p → ℤ} {U U' Z₀ J₀ K₀ : Selection p} {D : Prices r q} {T : Selection r}

theorem change_cost (c : Fin p → ℤ) (U Z₀ J₀ K₀ : Selection p) :
    cost (markedCost c (align J₀ Z₀ U)) K₀ - cost (markedCost c Z₀) K₀ =
    ∑ i ∈ K₀ ∩ U, (markedCost c (align J₀ Z₀ U) i - markedCost c Z₀ i) := by
  rw [cost,cost,← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset inter_subset_left ?_
  intro i e ne
  have u : i ∉ U := fun h => ne (mem_inter.mpr ⟨e,h⟩)
  simp [markedCost,workCost,mark,align,u]

theorem equal_change (e : J₀ ∩ U = K₀ ∩ U) :
    cost (markedCost c (align J₀ Z₀ U)) J₀ - cost (markedCost c Z₀) J₀ =
    cost (markedCost c (align J₀ Z₀ U)) K₀ - cost (markedCost c Z₀) K₀ := by
  rw [change_cost,change_cost,e]

theorem repaint (e : J₀ ∩ U = K₀ ∩ U) :
    Nested.account (markedCost c (align J₀ Z₀ U)) D J₀ T ν =
        Nested.account (markedCost c (align J₀ Z₀ U)) D K₀ T 0 ↔
    Nested.account (markedCost c Z₀) D J₀ T ν = Nested.account (markedCost c Z₀) D K₀ T 0 := by
  have := equal_change (c:=c) (Z₀:=Z₀) e
  unfold Nested.account potential
  omega


end NR15.Anchor
