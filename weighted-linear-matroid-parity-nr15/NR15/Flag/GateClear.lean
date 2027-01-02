import NR15.Flag.GateDeck

/-! Vanishing of the vacuum on real nonempty labels also implies
vanishing after triangular changes inside the child flags. -/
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
open NR53.Wedge.Recover NR15.Root.Tags
variable {D : Type} [DecidableEq D]
  {Q : H → Tagged F N D} {m : H} {T R : Set H}
  {w t : ℤ} {X Y : Channel F N} {B : Finset D}


namespace Deck

def present (Q : H → Tagged F N D) (T : Set H) (l : List C) :=
  {y | ∃ B w b x, Use Q T B w b x y ∧ (l ≠ [] → B ≠ ∅)}

variable (d : Deck Q T o stem v)
include d

theorem packed {l : List C} (h : (l.map o).Nodup) (s : ∀ i ∈ l, o i ∈ R) :
    (l.map (letter o stem v)).prod ∈ Submodule.span F (present Q R l) := by
  induction l generalizing R with
  | nil => exact Submodule.subset_span ⟨_,_,_,_,.empty _,fun e => (e rfl).elim⟩
  | cons i l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    have low : ∀ j ∈ l, o j ∈ R \ {o i} :=
      fun j e => ⟨s j (List.mem_cons_of_mem _ e),
        fun u => h.1 (List.mem_map.mpr ⟨_,e,u⟩)⟩
    rw [List.map_cons,List.prod_cons]
    apply product_span _ _ _ _ (d.original i) (ih h.2 low)
    rintro _ ⟨B,z,_,_,_,m⟩ _ ⟨_,_,_,_,q,_⟩
    refine ⟨_,_,_,_,.take (s i List.mem_cons_self) m q,?_⟩
    intro _ eq
    exact z (Finset.union_eq_empty.mp eq).1

theorem cleared {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N}
    (step : Step Q T P M hub)
    (vacuum : ∀ y, vac (M y) = vac (A.C y)) :
    Heavy.cleared A o stem v := by
  intro a n
  have x : a.val.toList ≠ [] := by
    intro e
    apply n
    exact Subtype.ext (by simpa using! e)
  have e : Submodule.span F (present Q T a.val.toList) ≤ LinearMap.ker
      ((vac.toLinearMap : Channel F N →ₗ[F] F).comp A.C) := by
    apply Submodule.span_le.mpr
    rintro y ⟨_,_,_,_,u,k⟩
    change vac (A.C y) = 0
    obtain ⟨_,_,_,m⟩ := step.send u
    rw [← vacuum,← step.pure m (k x),vac_spoke]
  exact e (d.packed (choice_nodup a) (fun i _ => d.inside i))

end Deck
end NR15.Flag.Pf.Tag.Setting
