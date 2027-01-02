import NR15.Flag.IssueOutside

/-! Deferred ordinary entries may be arbitrary in the local memory. -/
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


include l g

theorem fresh_at (u : j ∈ Wires.residual e H z.2.1) :
    Issue.fresh (A₀) j = n+j := tab_in 0 (fun i => n+i) (mem_range.mp (mem_sdiff.mp u).1)

theorem fresh_inj : Set.InjOn (Issue.fresh (A₀)) (sublist e H z.2.1 d) := by
  intro i u j v t
  rw [l.fresh_at g (mem_filter.mp u).1,l.fresh_at g (mem_filter.mp v).1] at t
  exact Nat.add_left_cancel t

include below in
theorem untouched (i : I) : Query.run (Script.cmds (x₀)) Z (e i) = Z (e i) := by
  apply Linked.off g (a₀:=Issue.fresh (A₀)) (d:=d)
  intro j h
  rw [l.fresh_at g (mem_filter.mp h).1]
  exact ((below i).trans_le (Nat.le_add_right _ _)).ne

include inj row prem
theorem inputs (i : I) (u : i ∈ touches e H χ z.2.1 d) : Z (e i) = Y i := by
  rw [prem, row i u.2]
  intro b
  obtain ⟨v,r,h⟩ := (l.active_iff g (d:=d) (n:=n)).mp b
  have w := inj h
  have q := u.1
  rw [← w] at q
  exact (q.resolve_left (not_not.mpr (l.set v))) |> fun b => Bool.false_ne_true (r.1.symm.trans b)

theorem updated (u : wants χ e z.2.1 d (tip v)) :
    M (e (tip v)) + Script.delta (x₀) (e (tip v)) Z =
      Y ⬝ᵥ (c).patch (pos v) := by
  rw [row _ u.2,Script.delta, l.multiplier g u]
  exact l.step g (l.inputs g inj row prem) u.2 u.1

theorem residual_read (p : Fin w.length) (u : p.val ∈ sublist e H z.2.1 d) :
    Query.run (Script.cmds (x₀)) Z (n+p.val) = Y ⬝ᵥ (c).patch p := by
  rw [← l.fresh_at g (d:=d) (n:=n) (mem_filter.mp u).1]
  exact l.extra g (l.inputs g inj row prem) (l.fresh_inj g) p u

end Linked
end NR15.Flag.Ordered.TF
