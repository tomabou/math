import NR15.Flag.IssueList

/-! The active list of the compiled stage has only the stated number of reference intervals. -/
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



include l g

theorem switch_count :
    Script.switches (x₀) ≤ (tickets χ H d + 1) * 2 := by
  let v : ℕ → J := fun i => if h : i < (Issue.ord (A₀)).1 then
    Classical.choose (l.locate g h) else Classical.choice ‹Nonempty J›
  have t (i) (h : i < (Issue.ord (A₀)).1) :
      key (v i) = (Issue.ord (A₀)).2 i ∧ wants χ e z.2.1 d (tip (v i)) ∧
      dst (B₀) i = e (tip (v i)) ∧ Issue.out (A₀) ((Issue.ord (A₀)).2 i) = (pos (v i)).val := by
    rw [show v i = Classical.choose (l.locate g h) from dite_eq_left h]
    exact Classical.choose_spec (l.locate g h)
  rw [Script.switches,ticket_count]
  apply l.bounded g v
  · intro i j m u
    rcases m.eq_or_lt with rfl|y
    · exact le_rfl
    exact ((l.sorted _ _).mpr (by
      rw [(t i (y.trans u)).1,(t j u).1]
      exact Issue.sorted y u)).le
  intro i b
  have h : i < (Issue.ord (A₀)).1 := b
  change (Script.entry (x₀) ((Script.list (x₀)).2 i)).1 = _
  rw [l.named_at g h,(t _ h).2.2.1,l.multiplier g (t _ h).2.1]

end Linked
end NR15.Flag.Ordered.TF
