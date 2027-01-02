import NR15.Flag.GateGrowth

/-! Count excess directions separately inside any chosen color. -/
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

def Enlarges (U W V : Submodule F (N → F)) :=
  ∃ x ∈ W, x ∈ V ∧ x ∉ U

theorem counted {V : Submodule F (N → F)} {cost : Prop} [Decidable cost]
    (m : U ≤ W) (e : cost → Enlarges U W V) :
    slices U V + (if cost then 1 else 0) ≤ slices W V := by
  split
  next h =>
    obtain ⟨_,x,v,g⟩ := e h
    exact slices_lt m x v g
  exact slices_le m

variable {V : Submodule F (N → F)} {l : Legs A start hub o stem v arm}

structure Palette (l : Legs A start hub o stem v arm)
    (order : J → ℕ) (V : Submodule F (N → F)) : Prop where
  primary : ∀ i, arm i ∈ V → ∃ x ∈ upper A start hub o stem v arm order i,
    x ∈ V ∧ l.read i x ≠ 0

local notation "G" => gate A start hub o stem v arm order
local notation "P" => upper A start hub o stem v arm order

def special (l : Legs A start hub o stem v arm)
    (order : J → ℕ) (V : Submodule F (N → F)) (i : J) :=
  Enlarges (gate A start hub o stem v arm order i).initial (l.slice order i) V

namespace Palette
variable (pal : Palette l order V)
include pal

theorem one (i : J) :
    slices (G i).initial V + ((if special l order V i then 1 else 0) +
    (if arm i ∈ V then 1 else 0)) ≤ slices (P i) V := by
  rw [← add_assoc]
  apply le_trans (Nat.add_le_add (counted (V:=V) l.forward id) le_rfl)

  apply counted
  · exact inf_le_left
  intro h
  obtain ⟨x,a,b,c⟩ := pal.primary i h
  exact ⟨x,a,b,fun r => c r.2⟩

theorem bound (q : Function.Injective order) (S : Finset J) :
    #(S.filter (special l order V)) + #(S.filter (fun j => arm j ∈ V)) ≤ finrank F V := by
  have t := height_count order q (fun i => slices (G i).initial V)
    (fun i => slices (P i) V) _ (finrank F V) pal.one
    (fun i j h => slices_le (below (extend_prior h))) S
    (fun _ _ => Submodule.finrank_mono inf_le_right)
  simpa only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using t

end Palette
end NR15.Flag.Pf.Tag.Setting
