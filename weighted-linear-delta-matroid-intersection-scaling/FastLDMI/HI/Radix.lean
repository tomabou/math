import FastLDMI.HI.Stable

/-!
# Linear-time stable rank passes, part 3

The direct double loop is a total fallback for an invalid input rank.
The certified search uses only the histogram and cursor branch.
-/
namespace FastLDMI.HI.Bins
open LDMI Finset

variable {U : Type} [DecidableEq U] [Fintype U] {r k : U → ℕ} {axis : Axis U}

def fast (axis : Axis U) (r k : U → ℕ) : U → ℕ :=
  let c := histogram k axis.indices
  let p := offsets c (peak k axis.indices)
  scatter k (order axis r) p (fun _ => 0)

def direct (axis : Axis U) (r k : U → ℕ) : U → ℕ := fun i =>
  (axis.indices.filter (fun j => precedes r k j i)).length

def radix (axis : Axis U) (r k : U → ℕ) : U → ℕ :=
  if check axis r then fast axis r k else direct axis r k

theorem fast_eq (h : check axis r = true) (k : U → ℕ) : fast axis r k = pass r k := by
  funext i
  have all := complete h
  have mem : i ∈ order axis r := List.mem_toFinset.mp (all.symm ▸ mem_univ _)
  rw [fast,offset k (sorted _ _) mem,prefix_count k axis.nodup (le_peak (axis.contains i)),
    axis.complete,all,pass]
  simp only [precedes,filter_or]
  exact (card_union_of_disjoint (disjoint_filter.mpr (fun _ _ a b => a.ne b.1))).symm

theorem direct_eq (axis : Axis U) (r k : U → ℕ) : direct axis r k = pass r k := by
  funext i
  rw [direct,← List.toFinset_card_of_nodup (axis.nodup.filter _),pass]
  congr 1
  ext y
  simp [axis.contains]

theorem radix_eq (axis : Axis U) (r k : U → ℕ) : radix axis r k = pass r k := by
  rw [radix]
  split
  · exact fast_eq ‹_› k
  exact direct_eq ..

end FastLDMI.HI.Bins
