import NR15.Flag.OrderedFree
import NR15.Flag.OrderedMerge
import NR15.Flag.GateDeck

/-! Interface for a single node. There is one distinguished candidate
for the unit. Other candidates are represented by a coordinate column
orthogonal to the stem coordinate functional. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier Submodule
variable {I K : Type} [DecidableEq I] [LinearOrder K]
  {blank i : I} {v : I → N → F} {label : I → Finset D} {rank : I → ℕ}

def code (j : N) (blank : I) (v : I → N → F) (i : I) : Channel F N :=
  if blank = i then 1 else spoke F j (v i)

structure Box (P : Tagged F N D) (j : N) (blank : I) (v : I → N → F)
    (label : I → Finset D) (rank : I → ℕ) : Prop where
  terms : Catalog F (applyAt P) (code j blank v) label rank
  indep : LinearIndependent F (code j blank v)
  order : Function.Injective rank
  last : ∀ i, i ≠ blank → rank blank < rank i
  clear : ∀ i, label i = ∅ ↔ i = blank
  empty : v blank = 0
  free : ∀ i, v i j = 0

namespace Box
variable (h : Box P j blank v label rank)
include h

theorem nonempty (d : i ≠ blank) : label i ≠ ∅ := mt (h.clear i).mp d

theorem columns (e : applyAt P B Y) :
    response (coord F j) Y ∈ span F (v '' {i | i ≠ blank}) := by
  apply (show span F (Set.range (code j blank v)) ≤
    (span F (v '' {i | i ≠ blank})).comap (response (coord F j)) from ?_)
    (h.terms.full _ _ e)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  change response (coord F j) (code j blank v i) ∈ span F (v '' {i | i ≠ blank})
  rw [code]
  split
  · simp [response]
  next z =>
    rw [spoke_read _ _ (h.free _)]
    exact subset_span ⟨i,Ne.symm z,rfl⟩

theorem original [Finite I] (d : i ≠ blank) :
    spoke F j (v i) ∈ span F {x | ∃ B, B ≠ ∅ ∧ applyAt P B x} := by
  have k := h.terms.inverse h.last (fun k => (h.clear k).mp) d
  rwa [code,ite_eq_right (Ne.symm d)] at k

theorem subindep {J : Type} {a : J → I} (inj : Function.Injective a)
    (used : ∀ j, a j ≠ blank) : LinearIndependent F (v ∘ a) := by
  apply LinearIndependent.of_comp (spoke F j)
  have eq : spoke F j ∘ (v ∘ a) = code j blank v ∘ a := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,code,
      ite_eq_right (Ne.symm (used i))]
  rw [eq]
  exact h.indep.comp _ inj

end Box
end NR15.Flag.Ordered
