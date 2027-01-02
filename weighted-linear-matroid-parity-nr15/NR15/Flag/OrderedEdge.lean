import NR15.Flag.OrderedRoute
import NR15.Flag.GateTake

/-! The two spaces in the valuation certificate agree exactly
with the strict prefixes of the input and output catalogs. -/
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

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

variable {m : ↥T} {i : Pick seed m} {a b : SideChoice seed m}

open Module
variable {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} [Fintype H]
  (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))

namespace TF
open NR15.Root
variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
    {h : I → I} {tip : All seed → I} {L : I → N → F}
    {ρ : I → ℕ} {w : NR15.Root.Flag.Sequence I F}
    (a₀ : Atlas (owner seed) h tip stem (vector seed v) L)
    (paid : ∀ i, ρ (tip i) = priority seed r i)

variable {l : Legs A d (stem m.val) (lights seed m) stem (wings seed v m) (cores seed v m)}
    (c : Coordinate l)

variable {src : Index (Wedge.extend L) w → ∀ i,U i}
  (stars : DNS.Spine.Stars (A.table L) h)
  (normal : NR15.Root.Flag.Normal (A.table L) h univ (d ∘ L) ρ w)
  (sm : ∀ i, pins h tip (select seed (src i)) = (w.get i.val).2)
  (tr : Trace F (Weak r) (sheet A d stem seed v) src
    (cols (Wedge.extend L) w) (rank (Wedge.extend L) w))
  {s : N → ℤ} {E G : Set N} {paint : Pick seed m → ℤ}
  (g : Certified l s E G paint)

local notation "Z" => Index (Wedge.extend L) w
local notation "X" => cols (Wedge.extend L) w
local notation "R₁" => rank (Wedge.extend L) w

local notation "B₁" => position seed r m
local notation "Trial" => sheet A d stem seed v
variable {pos : Pick seed m → Index (Wedge.extend L) w} {ss : Pick seed m → SideChoice seed m}
    (q : Focused l (position seed r m) (sheet A d stem seed v) (slot seed m) (Weak r) src
      (cols (Wedge.extend L) w) (rank (Wedge.extend L) w) pos ss)



include child q in
theorem incoming (i : Pick seed m) :
    (q.head i).input = high F (v m) (r m) i.val := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,t,rfl⟩
    exact Submodule.subset_span ⟨j.val,prior_iff.mp t,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨j,t,rfl⟩
  have t' : r m i.val < r m j := t
  have ne : j ≠ seed m :=
    fun e => t'.not_ge ((congrArg (r m) e).le.trans ((child m).last _ i.prop).le)
  let u : Pick seed m := ⟨_,ne⟩
  exact Submodule.subset_span ⟨u,prior_iff.mpr t',rfl⟩

include q in
theorem outgoing (P : (N → F) →ₗ[F] (N → F)) (i : Pick seed m) :
    (q.head i).initial.map P = high F (extra 0 (P ∘ X)) (aboveRank R₁) (some (pos i)) := by
  rw [extra_high,← map_high]
  rfl

end TF
end NR15.Flag.Ordered

