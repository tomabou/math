import NR15.Flag.IssueQuota

/-! The complete residual evaluation fee is bounded in both modes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


open Roster
variable {K : Matrix I I F} {h : I → I} {f : I → F}
    {ρ : I → ℕ} {H : Finset I} {χ : I → Bool} {cost : I → ℤ}
    {e : I → ℕ} {a : ℕ} {q : I → I → F}
    {z : Roster.Sheet F} {key : J → ℕ}

namespace Linked
variable [Nonempty J] (l : Linked z e H w tip ord key pos)
    (g : Wires.Honors K h f ρ H e χ cost a w z.2.1 q z.2.2)
    {v : J}
local notation "c" => braid l g
open Issue Wires Numerical
variable {d : Bool} 
local notation "A₀" => (Prod.mk (Roster.board z) (Prod.mk d n))
local notation "B₀" => (Issue.view A₀)
local notation "x₀" => (Issue.stage A₀)

open NR15.Root.Loom NR15.Root.DNS
variable (all : ∀ a ∈ H, ∃ v, tip v = a)
    (billed : Economy H χ e z.2.1) (free : LinearIndependent F (emitted w))


include g in
theorem extra_size :
    (Roster.extra z.2.1 d).1 = #(sublist e H z.2.1 d) := by
  have q : (Roster.extra z.2.1 d).1 = #(RangeCheck.support (Roster.extra z.2.1 d)) := by
    cases d
    · exact g.small.other.2.trans (congrArg card g.small.other.1.symm)
    have u := Trim.lists (z:=(Wires.outside z.2.1, Wires.palette z.2.1.1)) g.small.other
    exact u.2.trans (congrArg card u.1.symm)
  exact q.trans (congrArg card (Roster.keys (a:=fun _ => 0) (d:=d) g.small.other))

include billed in
theorem code_size :
    (Roster.focus z.2.1 d).1.1 ≤ 6 * (tickets χ H d+1) := by
  cases d
  · rw [total_tickets]
    exact billed.plain
  rw [dark_tickets]
  exact billed.dense.trans (Nat.mul_le_mul_right _ (by decide))

include l g all billed free in
theorem query_fee : Query.charge (Script.cmds (x₀)) ≤
    12 * ((tickets χ H d:ℝ)+1) := by
  change ((Roster.focus z.2.1 d).1.1:ℝ) + ((Roster.extra z.2.1 d).1:ℝ) + 1 ≤ _
  rw [extra_size g]
  have h := code_size billed (d:=d)
  have t := l.fresh_bound g all billed free (d:=d)
  exact_mod_cast (show (Roster.focus z.2.1 d).1.1 + #(sublist e H z.2.1 d) + 1 ≤
    12 * (tickets χ H d+1) by omega)

end Linked
end NR15.Flag.Ordered.TF
