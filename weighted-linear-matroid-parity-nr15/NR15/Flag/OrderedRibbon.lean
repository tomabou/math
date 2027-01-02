import NR15.Flag.OrderedLex
import NR15.Flag.OrderedRaw
import NR15.Flag.OrderedView
import NR15.Flag.GateSingle

/-! Match the ordinary local test to heavy-first priority and the
physical local merge. The same best successful side is used at
every heavy arm. -/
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

def sheet (A : Wedge.Form F (N → F)) (d : Dual F (N → F))
    (stem : H → N) (seed : ∀ i,U i) (v : ∀ i,U i → N → F) :=
  responseOn A d (letter (owner seed) stem (vector seed v)) ∘ select seed

abbrev lights (seed : ∀ i,U i) (m : ↥T) := owner seed ∘ small seed m
abbrev wings (seed : ∀ i,U i) (v : ∀ i,U i → N → F) (m : ↥T) :=
  vector seed v ∘ small seed m
abbrev cores (seed : ∀ i,U i) (v : ∀ i,U i → N → F) (m : ↥T) :=
  vector seed v ∘ big seed m

include child in
theorem ribbon (A : Wedge.Form F (N → F)) (d : Dual F (N → F)) (m : ↥T) :
    Ribbon A d (stem m.val) (lights seed m) stem (wings seed v m) (cores seed v m)
      (position seed r m) (sheet A d stem seed v) (ordered r seed m) (slot seed m) := by
  refine ⟨?_,fun _ _ p _ _ => slots_lt p,
    fun _ _ t => slots_prev (child m).order (child m).last t⟩
  intro i a
  rw [sheet,Function.comp_apply,slot_eq,responseOn,Function.comp_apply,
    (split seed m).joint_word]
  rfl

include child in
theorem tabulate (m : ↥T) (step : Step Q T P M j)
    (L : (N → F) →ₗ[F] (N → F)) (inj : Function.Injective L)
    (coeff : ∀ y, readAt j M y = L (test A d y)) :
    Raw j seed (matrix M stem seed v) (sheet A d stem seed v) L (ordered r seed m) := by
  refine ⟨blank_matrix step _ _ _,fun i n => earlier (first child i) n,
    fun _ n => pure_matrix child step n,?_,inj⟩
  intro i
  rw [product_eq]
  exact coeff _

end NR15.Flag.Ordered
