import NR15.Flag.OrderedResponse

/-! Both external passes recover the same principal when it is
requested in both colors. The black-only circuit is sufficient for
a black principal even if its correction representative is older. -/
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


variable {m : Mem F} {y₀ : I → F}
    (b₀ : Wires.odd z.2.1 (e (tip v)) = false)
    (old : m (e (tip v)) = y₀ (tip v))

include b₀ old in
theorem plain_value (prem : ∀ j ∈ Wires.inScope e H z.2.1, m (e j) = y₀ j) :
    Roster.update (board z) (key v) m
      (Wires.evaluate (Wires.plain z.2.1).1 m) = y₀ ⬝ᵥ (c).patch (pos v) := by
  apply l.response g b₀ old
  intro i u _
  have w := l.present ((Ratio.le (c).jump i).trans_lt u)
  exact g.small.add _ (l.set _) w.1 w.2 m y₀ prem

theorem same_color (u : i < (c).n) :
    χ (tip ((c).item i)) = χ (tip ((c).item ((c).offset i))) := by
  have h := l.coloring g (tone:=fun b => if b then 1 else 0) u
  cases x : χ (tip ((c).item i)) <;> cases y : χ (tip ((c).item ((c).offset i))) <;>
    simp [x,y] at h ⊢

include b₀ old in
theorem dark_value (prem : ∀ j ∈ Wires.inScope e H z.2.1 ∩ {i | χ i = true}, m (e j) = y₀ j)
    (t : χ (tip v) = true) :
    Roster.update (board z) (key v) m
      (Wires.evaluate (Wires.dense z.2.1).1 m) = y₀ ⬝ᵥ (c).patch (pos v) := by
  apply l.response g b₀ old
  intro i u r
  have w := l.present ((Ratio.le (c).jump i).trans_lt u)
  exact g.small.dark _ (l.set _) w.1 w.2
    ((l.same_color g u).symm.trans (r.symm ▸ t)) m y₀ prem

end Linked
end NR15.Flag.Ordered.TF
