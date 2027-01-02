import NR15.Flag.IssueOk

/-! The machine records all ordinary targets in the correct local order. -/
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

theorem locate (u : i < (Issue.ord (A₀)).1) :
    ∃ v, key v = (Issue.ord (A₀)).2 i ∧ wants χ e z.2.1 d (tip v) ∧
      dst (B₀) i = e (tip v) ∧ Issue.out (A₀) ((Issue.ord (A₀)).2 i) = (pos v).val := by
  obtain ⟨h,b⟩ := Issue.valid u
  obtain ⟨v,t⟩ := l.pack _ h
  refine ⟨v,t,(l.used_at g (n:=n) v).mp ?_,?_,?_⟩
  · rw [t]; exact b
  · change Issue.named (A₀) ((Issue.ord (A₀)).2 i) = _
    rw [← t,l.keyed]
  rw [← t,l.outputs g]

theorem covers_key (u : wants χ e z.2.1 d (tip v)) :
    ∃ i < (Issue.ord (A₀)).1, (Issue.ord (A₀)).2 i = key v ∧
      dst (B₀) i = e (tip v) ∧ Issue.out (A₀) ((Issue.ord (A₀)).2 i) = (pos v).val := by
  obtain ⟨i,h,t⟩ := Issue.hit (x:=(A₀)) (l.inside v) ((l.used_at g v).mpr u)
  refine ⟨i,h,t,?_,?_⟩
  · change Issue.named (A₀) ((Issue.ord (A₀)).2 i) = _
    rw [t,l.keyed]
  rw [t,l.outputs g]

theorem one_key (u : i < (Issue.ord (A₀)).1) (v : j < (Issue.ord (A₀)).1)
    (eq : dst (B₀) i = dst (B₀) j) : i = j := by
  obtain ⟨a,x,_,q,_⟩ := l.locate g u
  obtain ⟨b,y,_,r,_⟩ := l.locate g v
  have h := x.symm.trans ((congrArg key (l.same_input g (q.symm.trans (eq.trans r)))).trans y)
  rcases lt_trichotomy i j with d|d|d
  · exact ((Issue.sorted d v).ne h).elim
  · exact d
  exact ((Issue.sorted d u).ne h.symm).elim

end Linked
end NR15.Flag.Ordered.TF
