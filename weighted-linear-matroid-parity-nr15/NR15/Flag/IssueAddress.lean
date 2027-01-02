import NR15.Flag.IssueNext

/-! At most one live copy per address. Every new address lies in the current allocation block. -/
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


include l g all below

theorem lower (p : Fin w.length) (u : (N₀) p.val < n) :
    ∃ v, Wires.odd z.2.1 (e (tip v)) = false ∧ pos v = p ∧ e (tip v) = (N₀) p.val := by
  by_cases t : p.val ∈ Wires.residual e H z.2.1
  · rw [l.issued g t] at u; omega
  obtain ⟨v,b,rfl⟩ := l.leaves g all p t
  exact ⟨_,b,rfl,(l.reserved g b).symm⟩

theorem upper (p : Fin w.length) (u : n ≤ (N₀) p.val) :
    p.val ∈ Wires.residual e H z.2.1 ∧ (N₀) p.val = n+p.val := by
  by_cases t : p.val ∈ Wires.residual e H z.2.1
  · exact ⟨t,l.issued g t⟩
  obtain ⟨v,b,rfl⟩ := l.leaves g all p t
  rw [l.reserved g b] at u
  exact (u.not_gt (below _)).elim

theorem post_inj (p r : Fin w.length) (h : (N₀) p.val = (N₀) r.val) : p = r := by
  rcases lt_or_ge ((N₀) p.val) n with y|y
  · obtain ⟨v,_,t,e⟩ := l.lower g below all p y
    obtain ⟨a,_,s,u⟩ := l.lower g below all r (h ▸ y)
    exact t.symm.trans ((congrArg pos (l.same_input g
      (e.trans (h.trans u.symm)))).trans s)
  have i := (l.upper g below all p y).2
  have j := (l.upper g below all r (h ▸ y)).2
  exact Fin.ext (Nat.add_left_cancel (i.symm.trans (h.trans j)))

theorem post_fresh (p : Fin w.length) : (N₀) p.val < n+w.length := by
  rcases lt_or_ge ((N₀) p.val) n with y|y
  · exact y.trans_le (Nat.le_add_right _ _)
  rw [(l.upper g below all p y).2]
  exact Nat.add_lt_add_left p.isLt n

end Linked
end NR15.Flag.Ordered.TF
