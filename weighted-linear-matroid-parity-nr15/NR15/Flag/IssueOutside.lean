import NR15.Flag.IssueMark

/-! Every output is either the retained name of one ordinary target or indexed in the residual list. -/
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



variable (all : ∀ a ∈ H, ∃ v, tip v = a)
include l g

theorem keeps (u : Wires.odd z.2.1 (e (tip v)) = false) :
    (pos v).val ∉ Wires.residual e H z.2.1 := by
  intro p
  apply (mem_sdiff.mp p).2
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨l.set _,by simp [u]⟩,(l.point g _).symm⟩

include all in
theorem leaves (p : Fin w.length) (u : p.val ∉ Wires.residual e H z.2.1) :
    ∃ v, Wires.odd z.2.1 (e (tip v)) = false ∧ pos v = p := by
  have y : p.val ∈ (H.filter fun i => !(Wires.odd z.2.1 (e i))).image (Wires.unit z.2.1 ∘ e) :=
    by_contradiction fun b => u (mem_sdiff.mpr ⟨mem_range.mpr (p.isLt.trans_eq
      g.correct.size.symm),b⟩)
  obtain ⟨i,b,t⟩ := mem_image.mp y
  obtain ⟨v,rfl⟩ := all i (mem_filter.mp b).1
  exact ⟨v,by simpa using (mem_filter.mp b).2,Fin.ext ((l.point g _).trans t)⟩

theorem stayed (b : wants χ e z.2.1 d (tip v)) :
    Issue.after (B₀) (pos v).val = e (tip v) := by
  obtain ⟨i,h,y,t,q⟩ := l.covers_key g (n:=n) b
  rw [← q,← t]
  refine scatter_on (dest:=Issue.out (A₀) ∘ (Issue.ord (A₀)).2)
    (f:=dst (B₀)) h ?_
  intro k p m
  obtain ⟨u,_,_,s,r⟩ := l.locate g p
  exact s.trans ((congrArg (e ∘ tip) (l.inject (Fin.ext (r.symm.trans
    (m.symm.trans q))))).trans t.symm)

theorem issued (u : j ∈ Wires.residual e H z.2.1) :
    Issue.after (B₀) j = n+j := by
  unfold Issue.after
  rw [scatter_off]
  · exact tab_in 0 (fun j => n+j) (mem_range.mp (mem_sdiff.mp u).1)
  intro i h t
  obtain ⟨v,_,b,_,r⟩ := l.locate g (d:=d) (n:=n) h
  exact l.keeps g b.1 ((t.trans r) ▸ u)

end Linked
end NR15.Flag.Ordered.TF
