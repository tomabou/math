import NR15.Flag.GateBirth

/-! In each color the number of new representatives is bounded by
the number of non-heavy coordinates. This charge uses the same local
dimensions, independently of the count for exceptional arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}

variable {V : Submodule F (N → F)} {l : Legs A start hub o stem v arm}
local notation "B" => Birth A start hub o stem v arm order
local notation "D" => armed A start hub o stem v arm

namespace Palette
variable (pal : Palette l order V)
include pal

theorem pair (i : J) :
    slices (D (prior order i)) V + ((if arm i ∈ V then 1 else 0) +
      (if arm i ∈ V ∧ B i then 1 else 0)) ≤
      slices (D (insert i (prior order i))) V := by
  let M := D (prior order i) ⊔ Submodule.span F {arm i}
  have v : arm i ∈ M := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have t : M ≤ D (insert i (prior order i)) := by
    refine sup_le (armed_mono (Set.subset_insert _ _)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,Set.mem_insert _ _,rfl⟩)
  have x : arm i ∈ V → Enlarges (D (prior order i)) M V :=
    fun h => ⟨_,v,h,l.free _⟩
  rw [← add_assoc]
  apply le_trans (Nat.add_le_add (counted le_sup_left x) le_rfl)
  apply counted t
  rintro ⟨h,b⟩
  obtain ⟨x,a,w,n⟩ := pal.primary i h
  exact ⟨x,Submodule.mem_sup_left a,w,add_birth l b a n⟩

theorem counts (q : Function.Injective order) (S : Finset J) :
    #(S.filter (fun j => arm j ∈ V)) + #(S.filter (fun j => arm j ∈ V ∧ B j)) ≤
      finrank F V := by
  have t := height_count order q (fun i => slices (D (prior order i)) V)
    (fun i => slices (D (insert i (prior order i))) V) _ (finrank F V) pal.pair
    (fun i j h => slices_le (armed_mono (extend_prior h))) S
    (fun _ _ => Submodule.finrank_mono inf_le_right)
  simpa only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using t

theorem exceptions (q : Function.Injective order) (S : Finset J) :
    #(S.filter (fun j => arm j ∈ V ∧ (B j ∨ special l order V j))) ≤
      2 * (finrank F V - #(S.filter (fun j => arm j ∈ V))) := by
  let x := S.filter (fun j => arm j ∈ V ∧ B j)
  let y := S.filter (special l order V)
  have e : S.filter (fun j => arm j ∈ V ∧ (B j ∨ special l order V j)) ⊆ x ∪ y := by
    intro i m
    obtain ⟨a,b,c|c⟩ := mem_filter.mp m
    · exact mem_union_left _ (mem_filter.mpr ⟨a,b,c⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨a,c⟩)
  have h := pal.bound q S
  have k := pal.counts q S
  apply ((card_le_card e).trans (card_union_le _ _)).trans
  unfold x y
  omega

end Palette
end NR15.Flag.Pf.Tag.Setting
