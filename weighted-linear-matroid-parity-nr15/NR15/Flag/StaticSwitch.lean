import NR15.Flag.OrderedBraidWire
import NR15.Flag.GateColor
import NR15.Flag.OrderedZone

/-! A reset kills the preceding correction in the chronological
prefix. Before that prefix it contributes one unit of dimension
on side coordinates, in its own color. -/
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


theorem consecutive (h : i+1 < (c).stack.1) :
    (c).route.correction i ∈ priorSpan w (pos ((c).route.entry (i+1))) := by
  let u := (c).route.entry i
  let v := (c).route.entry (i+1)
  have a : Wires.active z.2.1 (e (tip u)) :=
    l.present ((c).entries.bounds _ (Nat.lt_of_succ_lt h))
  have b : Wires.active z.2.1 (e (tip v)) :=
    l.present ((c).entries.bounds _ h)
  have d : Wires.unit z.2.1 (e (tip u)) < Wires.unit z.2.1 (e (tip v)) := by
    rw [← l.point g,← l.point g]
    exact l.rise _ _ ((c).route.sorted _ h)
  have r : q (tip u) - Wires.jump z.2.2 (e (tip u)) (e (tip v)) • q (tip v)
      ∈ priorSpan w (pos v) := by
    rw [(l.first v).unique (g.primary _ (l.set _))]
    exact g.ratio _ (l.set _) _ (l.set _) a b d
  by_cases w₀ : Wires.jump z.2.2 (e (tip u)) (e (tip v)) = 0
  · rw [w₀,zero_smul,sub_zero] at r
    exact r
  exact ((c).switched h (Leads.flip ⟨_,w₀,r⟩)).elim

theorem spent (d : i < j) (u : j < (c).stack.1) :
    (c).route.correction i ∈ priorSpan w (pos ((c).route.entry j)) := by
  refine earlier_le ?_ (l.consecutive g ((Nat.succ_le_of_lt d).trans_lt u))
  rcases (show i+1 ≤ j from d).eq_or_lt with h|h
  · rw [h]
  exact (l.rise _ _ ((c).ordered _ _ ((c).entries.lt h u) ((c).entries.bounds _ u))).le

end Linked
end NR15.Flag.Ordered.TF
