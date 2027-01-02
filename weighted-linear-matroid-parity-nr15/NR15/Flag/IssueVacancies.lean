import NR15.Flag.IssueBlue

/-! Slots retained by ordinary heavy arms are disjoint from residual writes. -/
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


def ordinary (H : Finset I) (χ : I → Bool) (e : I → ℕ)
    (y : Flagged F) (d : Bool) :=
  H.filter fun i => wants χ e y d i

include l g all free in
theorem vacant :
    #(sublist e H z.2.1 d) + #(ordinary H χ e z.2.1 d) ≤ #(keptInputs univ χ d) := by
  let R := ordinary H χ e z.2.1 d
  let Q := Wires.unit z.2.1 ∘ e
  let X := sublist e H z.2.1 d
  let V := keptOutputs z.2.1 d
  have j : Set.InjOn Q R := by
    intro i u j v m
    obtain ⟨a,rfl⟩ := all i (mem_filter.mp u).1
    obtain ⟨b,rfl⟩ := all j (mem_filter.mp v).1
    exact congrArg tip (l.inject (Fin.ext ((l.point g _).trans (m.trans (l.point g _).symm))))
  have o : Disjoint X (R.image Q) := by
    apply disjoint_left.mpr
    intro i u v
    obtain ⟨i,k,rfl⟩ := mem_image.mp v
    obtain ⟨a,rfl⟩ := all i (mem_filter.mp k).1
    exact l.keeps g (mem_filter.mp k).2.1 (by rw [l.point g]; exact (mem_filter.mp u).1)
  have b : X ∪ (R.image Q) ⊆ V := by
    intro i u
    rcases mem_union.mp u with t|t
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp t).1).1,(mem_filter.mp t).2⟩
    obtain ⟨k,m,rfl⟩ := mem_image.mp t
    obtain ⟨a,rfl⟩ := all k (mem_filter.mp m).1
    apply mem_filter.mpr
    constructor
    · rw [g.correct.size]
      exact mem_range.mpr (g.index _ (l.set _))
    exact (mem_filter.mp m).2.2.imp_right fun b => (l.color_tip g).trans b
  rw [← card_image_iff.mpr j,← card_union_of_disjoint o]
  exact (card_le_card b).trans (dimension g free)

end Linked
end NR15.Flag.Ordered.TF
