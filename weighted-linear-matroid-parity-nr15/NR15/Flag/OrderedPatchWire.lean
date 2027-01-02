import NR15.Flag.OrderedPatch
import NR15.Flag.OrderedBraidWire

/-! The adjusted principal columns use the same fee and color
lookup as the exact solver output. Untouched ordinary arms are
literal coordinate vectors. -/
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


include l in
theorem inject : Function.Injective pos := by
  intro u v h
  apply l.single
  rcases lt_trichotomy (key u) (key v) with d|d|d
  · exact ((l.rise _ _ ((l.sorted _ _).mpr d)).ne h).elim
  · exact d
  exact ((l.rise _ _ ((l.sorted _ _).mpr d)).ne h.symm).elim

theorem price : ∀ p, solid cost (Wires.rates z.2.1.1 p.val) ((c).patch p) := by
  apply (c).preserves (fun p => g.correct.cost p.val p.isLt) l.first
  intro i m
  rw [l.pricing g m]
  exact l.amount g ((Ratio.le _ _).trans_lt m)

theorem color (tone : Bool → ℤ) : ∀ p, solid (tone ∘ χ)
    (tone (Wires.palette z.2.1.1 p.val)) ((c).patch p) := by
  apply (c).preserves (fun p j t => congrArg tone (g.correct.color p.val p.isLt j t)) l.first
  intro i m
  rw [l.coloring g (tone:=tone) m]
  exact l.hue g ((Ratio.le _ _).trans_lt m)

theorem retained (m : ¬Wires.active z.2.1 (e (tip v))) :
    (c).patch (pos v) = emitted w (pos v) := by
  unfold Braid.patch
  apply dite_eq_right
  rintro ⟨i,u,v₀⟩
  apply m
  rw [← l.inject v₀]
  exact l.present u

theorem leftover (m : p.val ∈ Wires.residual e H z.2.1) :
    (c).patch p = emitted w p := by
  unfold Braid.patch
  apply dite_eq_right
  rintro ⟨i,u,h⟩
  apply (mem_sdiff.mp m).2
  refine mem_image.mpr ⟨tip (l.item i),mem_filter.mpr ⟨l.set _,?_⟩,?_⟩
  · simp [(l.present u).1]
  exact (l.point g _).symm.trans (congrArg Fin.val h)

theorem plain (b : Wires.odd z.2.1 (e (tip v)) = false)
    (m : Wires.factor z.2.1 (e (tip v)) = 0) :
    (c).patch (pos v) = Skew.axis F (tip v) := by
  rw [l.retained g (fun u => u.2 m),(l.first _).unique (g.primary _ (l.set _)),
    (g.row _ (l.set _) b).row,m,zero_smul,add_zero]

theorem chosen (u : i < (c).n) :
    (c).patch (pos ((c).item i)) = (c).adjusted i :=
  (c).select l.rise u

end Linked
end NR15.Flag.Ordered.TF
