import NR15.Flag.IssuePay

/-! A listed ordinary input survives the color test exactly when
its own color is requested and it is not exceptional. -/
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


def wants (χ : I → Bool) (e : I → ℕ) (y : Flagged F) (d : Bool) (i : I) :=
  Wires.odd y (e i) = false ∧ (d = false ∨ χ i = true)
include l g

theorem color_tip : Wires.palette z.2.1.1 (Wires.unit z.2.1 (e (tip v))) = χ (tip v) :=
  (g.correct.color _ (g.index _ (l.set _)) _ (g.primary _ (l.set _)).seen).symm

theorem used_at (v : J) :
    Issue.used (A₀) (key v) ↔ wants χ e z.2.1 d (tip v) := by
  change (!Wires.odd z.2.1 (z.1.2 (key v)) &&
    (!d || Wires.palette z.2.1.1 (Wires.unit z.2.1 (z.1.2 (key v))))) = true ↔ _
  rw [l.names,l.color_tip g]
  simp [wants]

theorem same_input : Function.Injective (e ∘ tip) := by
  intro i j r
  apply l.inject
  exact Fin.ext ((l.point g i).trans ((congrArg (Wires.unit z.2.1) r).trans (l.point g j).symm))

omit g in
theorem keyed (v : J) : Issue.named (A₀) (key v) = e (tip v) := l.names _

theorem outputs (v : J) : Issue.out (A₀) (key v) = (pos v).val := by
  unfold Issue.out
  rw [l.keyed]
  exact (l.point g _).symm

end Linked
end NR15.Flag.Ordered.TF
