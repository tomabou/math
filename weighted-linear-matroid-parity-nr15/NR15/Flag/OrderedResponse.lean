import NR15.Flag.OrderedPatchWire

/-! Read the two terms of a normalized principal from its old
entry and one representative wire. The wire is never required
when the coefficient vanishes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section


namespace NR15.Flag.Roster
open NR53 NR15.Root.Flag

variable {F : Type} [Field F] [DecidableEq F]

def slot (x : Board F) (i : ℕ) := x.2.2.1 i - 1
def weight (x : Board F) (i : ℕ) := x.2.2.2 i
def update (x : Board F) (i : ℕ) (m d : Mem F) :=
  m (x.1.1.1.2 i) + weight x i * d (wire x (slot x i))

end NR15.Flag.Roster

namespace NR15.Flag.Ordered.TF

open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {t : ℤ}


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


theorem source (u : i < (c).n) :
    wire (board z) (Roster.slot (board z) (key ((c).item i))) =
      Wires.pointer z.2.1 (e (tip ((c).item ((c).offset i)))) := by
  obtain ⟨j,d,b,t⟩ := (c).covered u
  rw [Roster.slot,(l.placed g _).mpr ⟨d,b⟩,Nat.add_sub_cancel,l.reference g d,t]
  rfl

variable {m d : Mem F} {y₀ : I → F}
    (b : Wires.odd z.2.1 (e (tip v)) = false)
    (old : m (e (tip v)) = y₀ (tip v))

include old b in
theorem response
    (read : ∀ i < (c).n, (c).item i = v →
      d (Wires.pointer z.2.1 (e (tip ((c).item ((c).offset i))))) = y₀ ⬝ᵥ (c).pointer i) :
    Roster.update (board z) (key v) m d = y₀ ⬝ᵥ (c).patch (pos v) := by
  change m (z.1.2 (key v)) + (board z).2.2.2 (key v) *
    d (wire (board z) (Roster.slot (board z) (key v))) = _
  rw [l.names v,old]
  by_cases u : Wires.factor z.2.1 (e (tip v)) = 0
  · rw [l.unaltered g _ (fun h => h.2 u),l.plain g b u,zero_mul,add_zero,Skew.dot_axis]
  obtain ⟨i,w,rfl⟩ := l.covered (v:=v) ⟨b,u⟩
  change _ = y₀ ⬝ᵥ (c).patch (pos ((c).item i))
  rw [l.chosen g w,Braid.adjusted,dotProduct_add,dotProduct_smul,smul_eq_mul,Skew.dot_axis]
  change y₀ (tip ((c).item i)) + (board z).2.2.2 (key ((c).item i)) *
    d (wire (board z) (Roster.slot (board z) (key ((c).item i)))) = _
  rw [l.written g w,l.source g w,read i w rfl]

end Linked
end NR15.Flag.Ordered.TF
