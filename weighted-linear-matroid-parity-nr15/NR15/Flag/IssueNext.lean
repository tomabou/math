import NR15.Flag.IssueMaps

/-! Residual writes and persistent ordinary updates give the same target convention after either the full or the black evaluation. -/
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

variable {M Z : Mem F} {Y : I → F}
    (inj : Function.Injective e) (below : ∀ j, e j < n)
    (row : ∀ i, d = false ∨ χ i = true → M (e i) = Y i)
    (prem : ∀ j, ¬Script.marked (Issue.stage (board z,d,n)) j → Z j = M j)


local notation "N₀" => Issue.after (Issue.view (board z,false,n))
variable (all : ∀ a ∈ H, ∃ v, tip v = a)
include l g

theorem reserved (u : Wires.odd z.2.1 (e (tip v)) = false) :
    (N₀) (pos v).val = e (tip v) := l.stayed g ⟨u,.inl rfl⟩

include below in
theorem beyond (h : n ≤ i) : ¬Script.marked (x₀) i := by
  intro b
  obtain ⟨v,_,rfl⟩ := (l.active_iff g).mp b
  exact h.not_gt (below _)

include all inj below row
theorem written_value (p : Fin w.length) (v : Roster.relevant z.2.1 d p.val) :
    Script.change (x₀) M ((N₀) p.val) = Y ⬝ᵥ (c).patch p := by
  by_cases u : p.val ∈ Wires.residual e H z.2.1
  · rw [l.issued g u,Script.change,ite_eq_right (l.beyond g below (Nat.le_add_right _ _))]
    exact l.residual_read g inj row (fun _ _ => rfl) _ (mem_filter.mpr ⟨u,v⟩)
  obtain ⟨j,h,rfl⟩ := l.leaves g all p u
  change d = false ∨ Wires.palette z.2.1.1 (pos j).val = true at v
  rw [l.point g,l.color_tip g] at v
  have b : wants χ e z.2.1 d (tip j) := ⟨h,v⟩
  rw [l.reserved g h,Script.change,ite_eq_left ((l.active_iff g).mpr ⟨_,b,rfl⟩)]
  exact l.updated g inj row (fun _ _ => rfl) b

end Linked
end NR15.Flag.Ordered.TF
