import NR15.Flag.PaleRead

/-! Every new pair can be processed independently of every other.
The only old arm values needed are the black ones. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open scoped Classical
variable {F N H : Type} [Field F] [DecidableEq N] [Fintype N]
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} {L : (N → F) →ₗ[F] (N → F)}
  {j : N} {h x y z u v : N → F} {s : N → ℤ}

variable [DecidableEq H] [Fintype H]
    {T : Set H} [Fintype ↥T] {U : ↥T → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {seed : ∀ i,U i} {m : ↥T} {r : ∀ i,U i → ℕ}
    {stem : H → N} {w : ∀ i,U i → N → F}
    {π : ↥T → ℕ}

local notation "Y" => sheet A d stem seed w
local notation "P" => lights seed m
local notation "V" => wings seed w m
local notation "j₁" => stem (Subtype.val m)
local notation "h₁" => axis F (stem (Subtype.val m))

variable (un : d (axis F (stem m.val)) = 1) (a : L (axis F (stem m.val)) = 0)
    (q : Side seed m)
    (p : L (first stem q) = first stem q) (r' : L (second w q) = second w q)
    (pairing : A.val (first stem q) (second w q) = 0)
    (silent : d (paired A (axis F (stem m.val)) (first stem q) (second w q)) = 0)

include p r' in
theorem entry : L (Y (index seed m (some q) (seed m))) =
    twin (first stem q) (second w q) (d (first stem q)) (d (second w q)) := by
  rw [index,merge,dite_eq_left rfl,light_side,written,raw_one,straight p r']

include un a p r' pairing silent in
theorem extend (b : U m) (t : b ≠ seed m)
    (clean : A.val h₁ (w m b) = 0) :
    L (Y (index seed m (some q) b)) =
      light A d h₁ (w m b) (first stem q) (second w q) := by
  rw [index,merge,dite_eq_right t,full_side,written,Heavy.update,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.mulRight_apply,spoke,LinearMap.comp_apply,LinearMap.mulLeft_apply,basisElt]
  exact projection pairing clean un a p r' silent
end NR15.Flag.Ordered.Pale
