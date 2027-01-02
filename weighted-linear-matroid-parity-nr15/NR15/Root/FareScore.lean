import NR15.Root.FareBasis

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}
variable (e : Band.Setup N Q G H z η ε)

variable {p' q' j' i' Z' n' t' l : ℕ}
def tally (N Q G H m : ℕ) (ε η : ℝ) (t n i : ℕ) :=
  markup N Q G H m * budget N Q G H ε η t n i
def score (N Q G H m : ℕ) (ε η : ℝ) (t Z i : ℕ) :=
  tally N Q G H m ε η (4*t) (64*t + 32*Z) (8*(t+i))
local notation "kit₀" => Band.kit N Q G H
local notation "fee" => tally N Q G H m ε η
local notation "token" => ticket N Q G H m ε η
local notation "cost" => score N Q G H m ε η

theorem tally_add : fee (t+t') (n+n') (i+i') = fee t n i + fee t' n' i' := by
  rw [tally,budget_add,mul_add,tally,tally]
include e
theorem tally_mono (a : t ≤ t') (b : n ≤ n') (c : i ≤ i') :
    fee t n i ≤ fee t' n' i' := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le b
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le c
  rw [tally_add]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (e.budget_pos _ _ _))
theorem large : (N:ℝ)+1 ≤ token 0 0 0 := by
  have x := low (p:=0) (q:=0) (i:=0) e
  unfold ticket
  refine le_trans ?_ (le_mul_of_one_le_left (e.budget_pos ..) ?_)
  · linarith only [x,Nat.cast_nonneg (α:=ℝ) N]
  exact_mod_cast show 0 < markup N Q G H m by unfold markup; positivity
theorem score_pos (m t Z i : ℕ) : 0 ≤ score N Q G H m ε η t Z i :=
  mul_nonneg (Nat.cast_nonneg _) (e.budget_pos ..)
theorem score_end (u : Haul.cost kit₀ p q ≤ Z) :
    token p q 0 + ((N:ℝ)+1) ≤ cost (t+1) Z 0 := by
  apply (add_le_add le_rfl (large (m:=m) e)).trans
  unfold score
  unfold ticket
  change fee 1 (1+8*Haul.cost kit₀ p q) 0 + fee 1 1 0 ≤ _
  rw [←tally_add]
  exact tally_mono e (by omega) (by omega) (by omega)

theorem score_next (u : Haul.cost kit₀ p q + Haul.cost kit₀ p' q' + Z' ≤ 1 + Z)
    (v : i ≤ 4*(j+1)) :
    token p q i + token p q i + token p' q' 0 + ((N:ℝ)+1) + cost t Z' l ≤
    cost (t+1) Z (j+l) := by
  apply (add_le_add (add_le_add le_rfl (large (m:=m) e)) le_rfl).trans
  unfold score
  change fee 1 (1+8*Haul.cost kit₀ p q) i + fee 1 (1+8*Haul.cost kit₀ p q) i +
    fee 1 (1+8*Haul.cost kit₀ p' q') 0 + fee 1 1 0 + _ ≤ _
  rw [←tally_add,←tally_add,←tally_add,←tally_add]
  exact tally_mono e (by omega) (by omega) (by omega)

end NR15.Root.Fare
