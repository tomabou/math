import NR15.Flag.StaticSlot

/-! The representatives have the solver's recorded color and
therefore survive filtering exactly on the required reads. -/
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


variable {d : Bool} {m y : Mem F}

theorem hue_at (u : j < (c).stack.1) :
    black (board z) j = χ (tip ((c).route.entry j)) := by
  rw [black,l.group g u]
  exact (g.correct.color _ (g.index _ (l.set _)) _ (g.primary _ (l.set _)).seen).symm

theorem phase_at :
    phase (board z) d (key v) = j+1 ↔ j < (c).stack.1 ∧
      (c).within j v ∧ (d = false ∨ χ (tip ((c).route.entry j)) = true) := by
  rw [phase_iff,l.placed g,and_assoc]
  apply and_congr_right
  intro h
  rw [l.hue_at g h]

include l g in
theorem update_at (b : d = false ∨ χ (tip v) = true) :
    Roster.update (board z) (key v) m y = m (e (tip v)) +
      (Roster.op (board z) d (key v)).2 * y (Roster.op (board z) d (key v)).1 := by
  rw [Roster.update,Roster.op]
  change m (z.1.2 (key v)) + _ = _
  rw [l.names]
  by_cases a : Wires.active z.2.1 (e (tip v))
  · obtain ⟨i,u,rfl⟩ := l.covered a
    obtain ⟨j,r,q,h⟩ := (c).covered u
    have m : d = false ∨ χ (tip ((c).route.entry j)) = true := by
      change d = false ∨ χ (tip ((c).item ((c).stack.2 j))) = true
      rw [← h,← l.same_color g u]
      exact b
    rw [Roster.slot,(l.placed g (l.item i)).mpr ⟨r,q⟩,(l.phase_at g (v:=l.item i)).mpr ⟨r,q,m⟩]
  simp only [Roster.weight,l.unaltered g _ a,zero_mul]

end Linked
end NR15.Flag.Ordered.TF
