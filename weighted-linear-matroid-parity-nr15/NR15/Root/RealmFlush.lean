import NR15.Root.RealmYard

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}

theorem expand_removed (s : X ⊆ changes a b)
    (g : Eliminated (augmented M) (used o b U) B S)
    (d : Disjoint (removed I a X) S) :
    Eliminated (augmented M) (removed I a X ∪ used o b U) B S := by
  induction X using Finset.induction_on with
  | empty => simpa [removed] using g
  | @insert i X n ih =>
    have ne := mem_changes.mp (s (mem_insert_self i X))
    have dis : Disjoint ({plug I a i,tip I a i} : Finset (Axis I Y))
        (removed I a X ∪ used o b U) := by
      rw [disjoint_insert_left,disjoint_singleton_left]
      simp [used,n,ne]
    have eq : removed I a (insert i X) = {plug I a i,tip I a i} ∪ removed I a X :=
      biUnion_insert
    rw [eq,union_assoc]
    rw [eq,disjoint_union_left] at d
    exact ((socket M a i).clear (disjoint_union_right.mpr ⟨dis,d.1⟩)).chain
      (ih ((subset_insert _ _).trans s) d.2) subset_union_left subset_union_right

theorem flushing (g : Alt M) (mon : ∀ i, o i ≠ a i → o i ≠ b i)
    (su : Disjoint U Z) (v : Nonsingular (augmented M) (used o a U))
    (p : Nonsingular (remaining M o a U) (next o a b Z))
    (d : Disjoint (used o a U ∪ next o a b Z) S) :
    Hollow.Flush (remaining M o a U) (next o a b Z) (remaining M o b (U ∪ Z)) S := by
  have t := (advance mon su v).mp p
  obtain ⟨da,db⟩ := disjoint_union_left.mp d
  refine ⟨residual_alt (alternating g) v,residual_alt (alternating g) t,?_⟩
  have e := canonical v (disjoint_union_right.mpr ⟨disjoint (b:=b) su,da⟩)
  apply (e.factor_out db).mp
  rw [footprint mon] at d ⊢
  obtain ⟨u,y⟩ := disjoint_union_left.mp d
  exact expand_removed inter_subset_right (canonical t y) u

end NR15.Root.Board
