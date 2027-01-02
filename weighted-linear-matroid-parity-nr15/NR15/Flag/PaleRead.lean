import NR15.Flag.PaleCases

/-! Exact evaluation at a sparse pair slot. -/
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
def first (stem : H → N) (q : Side seed m) := axis F (stem (lights seed m q))
def second (w : ∀ i,U i → N → F) (q : Side seed m) := wings seed w m q

theorem hub (a : U m) (u : a ≠ seed m) :
    Y (index seed m none a) = twin h₁ (w m a) (d h₁) (d (w m a)) := by
  rw [index,merge,dite_eq_right u,full_side]
  have t : used stem V (tag seed m none) = 1 := by simp [used,product,tag,choices]
  rw [t,Heavy.update,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,mul_one]
  exact raw_one _ _ _ _

theorem written (q : Side seed m) :
    used stem V (tag seed m (some q)) =
      gen F (first (F:=F) stem q) * gen F (second w q) := by
  simp [used,product,tag]
  rfl

variable (un : d (axis F (stem m.val)) = 1) (a : L (axis F (stem m.val)) = 0)
    (keep : ∀ b, b ≠ seed m → L (w m b) = w m b)

include un a keep in
theorem base (b : U m) (t : b ≠ seed m) :
    L (Y (index seed m none b)) = w m b := by
  rw [hub b t,twin,un,one_smul,map_sub,map_smul,a,smul_zero,sub_zero,keep _ t]
end NR15.Flag.Ordered.Pale
