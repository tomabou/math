import FastLDMI.Arms.TJ.Cull.Blueprint

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}
theorem merge (v : Direct M) (p : Paint (view M 0) A L φ)
    (n : i ∈ A) (m : j ∈ A) (u : φ i ≠ φ j)
    (e : Arrange (color A φ (φ i)) (φ i) (color A φ (φ j)) (φ j) s a t b)
    (f : Duel M A φ L s a (M a) t b J w k P) :
    ∃ z, Encoded M A φ P b 1 k z ∧ k ∈ A ∧
      Blueprint M A L φ J (repaint φ w k) (restoreBoth M A φ i j P) a b k z
        (zone A L φ J w) := by
  have x := p.root (p.fixed _ n)
  have y := p.root (p.fixed _ m)
  have h := e.matchup p x y (color_apart A u)
  obtain ⟨d,j₀,g⟩ := f.endpoints h
  obtain ⟨z,o⟩ := model v f h
  have ast : a ∈ s := by cases e <;> first | exact x.mem | exact y.mem
  have bst := h.early.mem
  have ra : a ∈ roots A φ := Root.is_root p ⟨h.late,ast⟩
  have rb := h.early.is_root p
  obtain ⟨ha,hb,hr⟩ := range_ok (L:=L) (φ:=φ) (w:=w) j₀ ast bst h.late.subset h.early.subset
  obtain ⟨hk,hu,ht⟩ := only_root p g.root d.sub j₀
  refine ⟨z,by simpa only [v _,Term.size] using o.parsed,g.root.subset g.root.mem,
    ⟨fun r => disjoint_left.mp h.sep ast (r.symm ▸ bst),
      fun r => ha (o.used r),fun r => hb (o.used r),o.fresh,?_⟩,
    mem_union_left _ (mem_inter.mpr ⟨ra,g.left ast⟩),
    mem_union_left _ (mem_inter.mpr ⟨rb,g.right bst⟩),
    o.used.trans hr,hk,hu,zone_sub j₀,ht,?_,?_⟩
  · intro ρ
    have run := o.exact ρ
    rw [v,Term.val] at run
    exact run
  · intro ρ t q
    have o := e.restore t (t.root (t.fixed _ n)) (t.root (t.fixed _ m))
      (color_apart A u) (f.safe ρ)
    exact ((Report.merge t n m o).fail q).2.1
  intro a u
  by_cases t : a ∈ w
  · exact .inl (if_pos t)
  exact .inr ((if_neg t).trans (mem_roots.mp u).2)

end Cull

end
end FastLDMI.Arms.TJ
