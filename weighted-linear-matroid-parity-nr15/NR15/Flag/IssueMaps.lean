import NR15.Flag.IssueInputs

/-! Pointwise and delayed execution of a stage have the same observations. -/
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


include l g below inj row

theorem maps : Script.Maps (x₀) M (Script.change (x₀) M) := by
  intro Z p
  constructor
  · intro i u
    rw [Script.change,ite_eq_left u]
    obtain ⟨v,r,rfl⟩ := (l.active_iff g).mp u
    exact (l.updated g inj row p r).trans (l.updated g inj row (fun _ _ => rfl) r).symm
  intro i
  by_cases u : Script.marked (x₀) i
  · rw [ite_eq_left u]
    obtain ⟨v,r,rfl⟩ := (l.active_iff g).mp u
    exact l.untouched g below _
  rw [ite_eq_right u,Script.change,ite_eq_right u]
  by_cases j : ∃ k ∈ sublist e H z.2.1 d, n+k = i
  · obtain ⟨k,b,rfl⟩ := j
    have t : k < w.length := by
      rw [← g.correct.size]
      exact mem_range.mp (mem_sdiff.mp (mem_filter.mp b).1).1
    exact (l.residual_read g inj row p ⟨k,t⟩ b).trans
      (l.residual_read g inj row (fun _ _ => rfl) ⟨k,t⟩ b).symm
  have a (X : Mem F) : Query.run (Script.cmds (x₀)) X i = X i := by
    apply Linked.off g (a₀:=Issue.fresh (A₀)) (d:=d)
    intro k b r
    rw [l.fresh_at g (mem_filter.mp b).1] at r
    exact j ⟨k,b,r.symm⟩
  rw [a,a,p _ u]

end Linked
end NR15.Flag.Ordered.TF
