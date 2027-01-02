import NR15.Flag.IssueIntervals
import NR15.Root.Entrance

/-! Only a light-side quota of new names is needed, including the one-color schedule. -/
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
    {Z : ℕ} (billed : NR15.Root.TF.Reply K h f ρ H e χ cost a w q z.2 Z)


include billed in
theorem unused_scaled : #(keptInputs (outsideException H e z.2.1) χ d) ≤ 4 * (tickets χ H d+1) := by
  cases d
  · rw [all_inputs,total_tickets]
    exact billed.extra
  rw [some_inputs,dark_tickets]
  exact billed.dark.trans (Nat.mul_le_mul_right _ (by decide))

include l all billed in
theorem fresh_scaled : #(sublist e H z.2.1 d) ≤ 5 * (tickets χ H d+1) := by
  have a : keptInputs H χ d ⊆
      ordinary H χ e z.2.1 d ∪ keptInputs (outsideException H e z.2.1) χ d := by
    intro i u
    obtain ⟨b,r⟩ := mem_filter.mp u
    cases t : Wires.odd z.2.1 (e i) with
    | false => exact mem_union_left _ (mem_filter.mpr ⟨b,t,r⟩)
    | true => exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨b,t⟩,r⟩)
  have u := (card_le_card a).trans (card_union_le _ _)
  have v := unused_scaled (d:=d) billed
  have t := l.vacant billed.valid all billed.accepted.independent (d:=d)
  unfold tickets at *
  omega

include billed in
theorem charge_scaled : (Roster.focus z.2.1 d).1.1 ≤ (tickets χ H d+1)*Z := by
  cases d
  · rw [total_tickets]
    exact billed.short
  rw [dark_tickets]
  exact billed.block

include l all billed in
theorem fee_scaled : Query.charge (Script.cmds (x₀)) ≤
    ((tickets χ H d:ℝ)+1) * (Z+6:ℝ) := by
  change ((Roster.focus z.2.1 d).1.1:ℝ) + ((Roster.extra z.2.1 d).1:ℝ) + 1 ≤ _
  rw [extra_size billed.valid]
  have h := charge_scaled billed (d:=d)
  have t := l.fresh_scaled all billed (d:=d)
  exact_mod_cast (show (Roster.focus z.2.1 d).1.1 + #(sublist e H z.2.1 d) + 1 ≤
    (tickets χ H d+1) * (Z+6) by rw [Nat.mul_add]; omega)

end Linked
end NR15.Flag.Ordered.TF
