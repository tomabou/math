import NR15.Flag.GateChanges
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A dimension account for two kinds of excess. At one insertion
count the usual arm and a possible additional direction of its color. -/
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

def slices (U W : Submodule F (N → F)) := finrank F ↥(U ⊓ W)

theorem slices_le {V : Submodule F (N → F)} (h : U ≤ W) :
    slices U V ≤ slices W V :=
  Submodule.finrank_mono (inf_le_inf h le_rfl)

theorem slices_lt {V : Submodule F (N → F)} (h : U ≤ W)
    (a : x ∈ W) (b : x ∈ V) (c : x ∉ U) :
    slices U V < slices W V :=
  Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (inf_le_inf h le_rfl) fun r => c (r (show x ∈ W ⊓ V from ⟨a,b⟩)).1)

theorem height_count
    (order : J → ℕ) (q : Function.Injective order)
    (before after cost : J → ℕ)
    (r : ℕ) (fee : ∀ j, before j + cost j ≤ after j)
    (next : ∀ i j, order i < order j → after i ≤ before j)
    (S : Finset J) (top : ∀ i ∈ S, after i ≤ r) :
    ∑ i ∈ S, cost i ≤ r := by
  induction S using Finset.induction_on_max_value order generalizing r with
  | empty => simp
  | insert i S h m ih =>
    rw [sum_insert h,add_comm]
    have x : ∑ j ∈ S, cost j ≤ before i := by
      apply ih
      intro j b
      exact next _ _ ((m j b).lt_of_ne (fun e => h (q e ▸ b)))
    exact (Nat.add_le_add x le_rfl).trans ((fee _).trans (top i (mem_insert_self ..)))

end NR15.Flag.Pf.Tag.Setting
