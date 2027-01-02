import NR15.Flag.IssueRates
import NR15.Flag.ScriptBounds

/-! The static target list is bijective and inherits heavy-arm order. -/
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

theorem pinned_key (h : Script.pinned (x₀) j i) :
    ∃ v, key v = (Issue.ord (A₀)).2 i ∧ wants χ e z.2.1 d (tip v) ∧ e (tip v) = j := by
  obtain ⟨v,a,b,r,_⟩ := l.locate g (n:=n) (d:=d) h.1
  exact ⟨_,a,b,r.symm.trans ((l.named_at g h.1).symm.trans h.2)⟩

theorem listed : Script.Listed (x₀) := by
  refine ⟨l.distinct_names g,fun i => ?_⟩
  rw [l.active_iff g]
  constructor
  · rintro ⟨v,b,rfl⟩
    obtain ⟨j,u,k,t,_⟩ := l.covers_key g (n:=n) b
    exact ⟨j,u,(l.named_at g u).trans t⟩
  rintro ⟨j,h⟩
  obtain ⟨v,_,b,t⟩ := l.pinned_key g h
  exact ⟨v,b,t⟩

theorem ahead (i j : J) (a : Script.marked (x₀) (e (tip i)))
    (b : Script.marked (x₀) (e (tip j))) :
    Script.ahead (x₀) (e (tip i)) (e (tip j)) ↔ key i < key j := by
  obtain ⟨p,h⟩ := ((l.listed g).shown _).mp a
  obtain ⟨r,t⟩ := ((l.listed g).shown _).mp b
  obtain ⟨v,k,_,w⟩ := l.pinned_key g h
  obtain ⟨u,m,_,s⟩ := l.pinned_key g t
  have vi : v = i := l.same_input g w
  have uj : u = j := l.same_input g s
  subst v u
  rw [k,m]
  constructor
  · intro d
    exact Issue.sorted ((l.listed g).follows h t d) t.1
  intro y
  refine ⟨p,r,h,t,?_⟩
  rcases lt_trichotomy p r with a|a|a
  · exact a
  · exact (y.ne (congrArg _ a)).elim
  exact (y.not_ge (Issue.sorted a h.1).le).elim

end Linked
end NR15.Flag.Ordered.TF
