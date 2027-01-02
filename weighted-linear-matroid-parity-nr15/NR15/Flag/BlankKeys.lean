import NR15.Flag.IssueOutside
import NR15.Flag.BundleAttach
import NR15.Flag.Fringe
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


def Blank (u : Bundle.Packet) := ∀ i, Bundle.count u ≤ i → Bundle.name u i = 0

theorem blank_white (y : Bundle.Fringe.Input) : Blank (Bundle.Fringe.finish y) :=
  fun _ h => tab_out 0 _ h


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



variable (all : ∀ a ∈ H, ∃ v, tip v = a)
include l g


theorem blank (h₀ n : ℕ) : Blank (Bundle.issued (Bundle.delivery z n h₀)) := by
  intro j e
  change Wires.len z.2.1.1 ≤ j at e
  change Issue.after (Issue.view (Roster.board z,false,n)) j = 0
  unfold Issue.after
  rw [scatter_off]
  · exact tab_out 0 _ e
  intro i h t
  obtain ⟨v,_,_,_,r⟩ := l.locate g (d:=false) (n:=n) h
  have q : j = (pos v).val := t.trans r
  exact e.not_gt (q.trans_lt ((pos v).isLt.trans_eq g.correct.size.symm))

end Linked
end NR15.Flag.Ordered.TF
