import NR15.Flag.IssueKeys

/-! Exact active-target test, rank and arithmetic lookup. -/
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



include l g

theorem named_at (u : i < (Issue.ord (A₀)).1) :
    (Script.list (x₀)).2 i = dst (B₀) i :=
  tab_in 0 (dst (B₀)) u

theorem distinct_names : Set.InjOn (Script.list (x₀)).2 (range (Script.list (x₀)).1) := by
  intro i a j b t
  have h : i < (Issue.ord (A₀)).1 := mem_range.mp a
  have v : j < (Issue.ord (A₀)).1 := mem_range.mp b
  rw [l.named_at g h,l.named_at g v] at t
  exact l.one_key g h v t

theorem active_iff : Script.marked (x₀) j ↔
    ∃ v, wants χ e z.2.1 d (tip v) ∧ e (tip v) = j := by
  change Issue.flags (B₀) j = true ↔ _
  constructor
  · intro b
    by_contra! m
    have y : Issue.flags (B₀) j = false := by
      apply scatter_off
      intro k h p
      obtain ⟨v,_,q,r,_⟩ := l.locate g (d:=d) (n:=n) h
      exact m v q (r.symm.trans p.symm)
    exact Bool.false_ne_true (y.symm.trans b)
  rintro ⟨v,u,rfl⟩
  obtain ⟨i,h,_,p,_⟩ := l.covers_key g (n:=n) u
  rw [← p]
  exact scatter_on h (fun _ _ _ => rfl)

theorem multiplier (u : wants χ e z.2.1 d (tip v)) :
    Script.entry (x₀) (e (tip v)) = Roster.op (board z) d (key v) := by
  obtain ⟨i,h,y,p,_⟩ := l.covers_key g (n:=n) u
  rw [← p,← y]
  exact scatter_on (dest:=dst (B₀)) (f:=fun j => Roster.op (board z) d ((Issue.ord (A₀)).2 j))
    h (fun _ r e => by rw [l.one_key g h r e])

end Linked
end NR15.Flag.Ordered.TF
