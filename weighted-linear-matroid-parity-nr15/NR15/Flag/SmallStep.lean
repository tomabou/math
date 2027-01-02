import NR15.Flag.SmallCode

/-! Evaluation of the ordinary correction needs the small inputs
only. The old value of this target may still be pending. -/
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

open Wires Numerical

variable {d : Bool} {m : Mem F} {y : I → F} {a₀ : Mem ℕ}
def touches (e : I → ℕ) (H : Finset I) (χ : I → Bool) (x : Flagged F) (d : Bool) :=
  {i | i ∈ inScope e H x ∧ (d = false ∨ χ i = true)}

variable (row : ∀ i ∈ touches e H χ z.2.1 d, m (e i) = y i)
include row

theorem step (b : d = false ∨ χ (tip v) = true)
    (idle : Wires.odd z.2.1 (e (tip v)) = false) :
    y (tip v) + (Roster.op (board z) d (key v)).2 *
      evaluate (Roster.focus z.2.1 d).1 m (Roster.op (board z) d (key v)).1 =
      y ⬝ᵥ (c).patch (pos v) := by
  let f := fun _ : ℕ => y (tip v)
  rw [show y (tip v) = f (e (tip v)) from rfl,← l.update_at g b]
  apply l.response g idle (old:=rfl)
  intro i u r
  have w := l.present ((Ratio.le (c).jump i).trans_lt u)
  cases d
  · exact g.small.add _ (l.set _) w.1 w.2 m y (fun j h => row j ⟨h,.inl rfl⟩)
  have p : χ (tip v) = true := b.resolve_left (by decide)
  exact g.small.dark _ (l.set _) w.1 w.2
    ((l.same_color g u).symm.trans (r.symm ▸ p)) m y (fun j h => row j ⟨h.1,.inr h.2⟩)

end Linked
end NR15.Flag.Ordered.TF
