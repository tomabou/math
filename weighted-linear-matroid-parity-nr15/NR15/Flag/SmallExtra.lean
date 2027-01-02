import NR15.Flag.SmallStep

/-! Each residual output is a true patched column written to a
fresh name. Memory elsewhere is untouched by this local program. -/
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

def sublist (e : I → ℕ) (H : Finset I) (x : Flagged F) (d : Bool) :=
  (residual e H x).filter (Roster.relevant x d)

variable (row : ∀ i ∈ touches e H χ z.2.1 d, m (e i) = y i)
    (names : Set.InjOn a₀ (sublist e H z.2.1 d))

include row names in
theorem extra (p : Fin w.length) (u : p.val ∈ sublist e H z.2.1 d) :
    Query.run (Roster.fork z.2.1 d a₀) m (a₀ p.val) = y ⬝ᵥ (c).patch p := by
  have r := (mem_filter.mp u).1
  have b := (mem_filter.mp u).2
  have k := Roster.keys (a:=a₀) (d:=d) g.small.other
  rw [l.leftover g r]
  change Query.run (Roster.fork z.2.1 d a₀) m (Query.target (Roster.fork z.2.1 d a₀) p.val) = _
  rw [Query.read (by rw [k]; exact u) (by rw [k]; exact names)]
  change evaluate (Roster.focus z.2.1 d).1 m ((Roster.focus z.2.1 d).2 p.val) - 0 * m 0 = _
  rw [zero_mul,sub_zero]
  cases d
  · exact g.small.all m y (fun j h => row j ⟨h,.inl rfl⟩) _ p.isLt r
  exact g.small.black m y (fun j h => row j ⟨h.1,.inr h.2⟩) _ p.isLt
    ⟨r,b.resolve_left (by decide)⟩

include g in
theorem off (h : ∀ j ∈ sublist e H z.2.1 d, i ≠ a₀ j) :
    Query.run (Roster.fork z.2.1 d a₀) m i = m i := by
  apply Query.off
  rw [Roster.keys g.small.other]
  exact h

end Linked
end NR15.Flag.Ordered.TF
