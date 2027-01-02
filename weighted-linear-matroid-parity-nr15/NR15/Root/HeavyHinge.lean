import NR15.Root.HeavyCase

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable {x : TF.Request F} {G : Finset I} {ρ : I → ℕ} {a b : ℕ} {d : Bool}
local notation "sz" => Fintype.card I
local notation "unit" => insert i G
local notation "side" => univ \ insert i G

variable (s : Stored K h e χ v) (a₀ : Stars K h) (g : Graded K χ Bool.not)
  (pr : Graded K p Neg.neg) (y₀ : UnitStar h i (insert i G))
local notation "N₀" => Fintype.card I

include y₀ s in
theorem hinge_stacks :
    Stack.Lists (inner v (e i)) ((unit).image e) ∧
      Stack.Lists (outer v (e i)) ((side).image e) := by
  constructor
  · have t := extract_ok s (S:=univ) s.all
      (q:=fun j => decide (up v j = e i)) (T:=unit) (by
        intro k
        rw [decide_eq_true_eq,s.index,s.inj.eq_iff]
        exact (y₀.2 k).symm)
    rw [univ_inter] at t
    exact t
  have t := extract_ok s (S:=univ) s.all
    (q:=fun j => decide (up v j ≠ e i)) (T:=side) (by
      intro k
      simp [s.index,s.inj.eq_iff,y₀.2 k])
  rw [univ_inter] at t
  exact t

include y₀ in
theorem side_closed : AllOrNone h (side) := by
  intro j m k d
  exact mem_sdiff.mpr ⟨mem_univ _,fun r =>
    (mem_sdiff.mp m).2 (unit_closed y₀ _ r _ d.symm)⟩

include y₀ in
theorem side_less (t : U ⊆ side) : U.card ≤ Loom.quota G := by
  have w : U ⊆ univ \ G := t.trans (sdiff_subset_sdiff (Subset.refl _) (subset_insert ..))
  have r := card_le_card w
  rw [card_sdiff_of_subset (subset_univ G),card_univ] at r
  exact r

theorem single_code (s : Stack.Lists l (T.image e)) :
    Print e [.second T i] (single F l (e i)) :=
  ⟨rfl,fun k h => by
    obtain rfl : k = 0 := by simpa using h
    exact ⟨s,rfl,rfl⟩⟩

end NR15.Root.Partition
