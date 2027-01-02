import NR15.Flag.IssueAddress
import NR15.Root.Allowances

/-! A solver output requires one available input dimension in its own color. -/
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


def keptInputs (H : Finset I) (χ : I → Bool) (d : Bool) :=
  H.filter fun i => d = false ∨ χ i = true
def keptOutputs (z : Wires.Flagged F) (d : Bool) :=
  (range (Wires.len z.1)).filter (Roster.relevant z d)
def tickets (χ : I → Bool) (H : Finset I) (d : Bool) :=
  #(keptInputs univ χ d) - #(keptInputs H χ d)

include g free in
theorem dimension :
    #(keptOutputs z.2.1 d) ≤ #(keptInputs univ χ d) := by
  let S := keptOutputs z.2.1 d
  let E : Set I := {i | d = false ∨ χ i = true}
  let v (p : ↥S) : Fin w.length :=
    ⟨p.val,(mem_range.mp (mem_filter.mp p.prop).1).trans_eq g.correct.size⟩
  have h (p : ↥S) : emitted w (v p) ∈ zone F E := by
    apply zone_iff.mpr
    intro i y
    exact ((mem_filter.mp p.prop).2).imp_right fun a =>
      (g.correct.color p.val (v p).isLt i y).trans a
  let y (p : ↥S) := (⟨_,h p⟩ : zone F E)
  have u : LinearIndependent F y := by
    apply LinearIndependent.of_comp (zone F E).subtype
    exact free.comp v fun _ _ k => Subtype.ext (congrArg Fin.val k)
  have b := u.fintype_card_le_finrank.trans (zone_bound F E)
  rw [Fintype.card_coe] at b
  unfold keptInputs
  convert b using 1 <;> congr 2

theorem ticket_count : tickets χ H d =
    #(univ.filter fun i => i ∉ H ∧ (d = false ∨ χ i = true)) := by
  have k : keptInputs H χ d ⊆ keptInputs univ χ d := filter_subset_filter _ (subset_univ H)
  have t : keptInputs univ χ d \ keptInputs H χ d =
      univ.filter fun i => i ∉ H ∧ (d = false ∨ χ i = true) := by
    ext i; simp only [keptInputs,mem_sdiff,mem_filter,mem_univ,true_and]; tauto
  rw [tickets,← card_sdiff_of_subset k,t]

end Linked
end NR15.Flag.Ordered.TF
