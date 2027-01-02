import NR15.Flag.OrderedGroup

/-! A block away from the two ends admits the valuation estimate
throughout its full interval. The four boundary blocks use either
the light pass or a single price slice. -/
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

namespace Braid
variable (c : Braid w tip ord pos)
    {K : Matrix I I F} {h : I → I} {f : I → F}
    (term : ∀ i < c.n, Finishes K h f w (tip (c.item i)))
    {price : J → ℤ}
    (uniform : ∀ i < c.n, price (c.item i) = price (c.item (c.offset i)))
    {α β : ℤ} {L : ℕ} {a : J}

include term in
theorem cross (u : j < c.stack.1) (v : c.within j a)
    (l : 0 < L) (d : L ≤ c.depth j) :
    Nonempty (Cross K h f w tip ord pos a L) := by
  have y : L ≤ j-1 ∧ L ≤ c.stack.1-(j+2) := le_min_iff.mp d
  have e : c.route.n = c.stack.1 := rfl
  have done : ∀ i < c.route.n, Finishes K h f w (tip (c.route.entry i)) :=
    fun i b => term _ (c.entries.bounds i b)
  rcases v.1.eq_or_lt with v₀|v₀
  · have p : j-1+1 = j := by omega
    refine ⟨c.route,j,u,done,c.clear_next,?_,v₀.ge,by omega,by omega⟩
    exact (c.route.sorted (j-1) (by omega)).trans_eq (by rw [p,v₀])
  refine ⟨c.route,j+1,by omega,done,c.clear_next,v₀,?_,by omega,by omega⟩
  have f : j+1 < c.stack.1 := by omega
  exact v.2.trans (c.window (c.ends u).1 f (c.ends u).2).2.le

include term uniform in
theorem edge (u : j < c.stack.1) (v : c.within j a)
    (α₀ : price (c.route.entry j) ≠ α) (β₀ : price (c.route.entry j) ≠ β) :
    Visit K h f w tip ord pos price α β a 1 := by
  have l : Interior K h f w tip pos (c.route.entry j) :=
    ⟨term _ (c.entries.bounds _ u),_,_,c.route.present j u⟩
  have r : Interior K h f w tip pos (c.item (c.last j)) :=
    ⟨term _ (c.ends u).1,_,_,c.present _ (c.ends u).1⟩
  have e := c.prices uniform u
  exact Or.inr ⟨rfl,_,_,v.1,v.2,l,α₀,β₀,r,mt (e.symm.trans ·) α₀,mt (e.symm.trans ·) β₀⟩

include term uniform in
theorem visits (u : j < c.stack.1) (v : c.within j a)
    (α₀ : price (c.route.entry j) ≠ α) (β₀ : price (c.route.entry j) ≠ β)
    (l : 0 < L) (d : L ≤ max 1 (c.depth j)) :
    Visit K h f w tip ord pos price α β a L := by
  rcases le_max_iff.mp d with m|m
  · have e : L = 1 := by omega
    subst L; exact c.edge term uniform u v α₀ β₀
  exact Or.inl (c.cross term u v l m)

include term uniform in
theorem classify (u : j < c.stack.1) (l : 0 < L) (d : L ≤ max 1 (c.depth j)) :
    (∀ a, c.within j a → Visit K h f w tip ord pos price α β a L) ∨
    (L = 1 ∧ (price (c.route.entry j) = α ∨ price (c.route.entry j) = β)) := by
  by_cases m : L ≤ c.depth j
  · exact Or.inl fun _ v => Or.inl (c.cross term u v l m)
  by_cases n : price (c.route.entry j) = α ∨ price (c.route.entry j) = β
  · exact Or.inr ⟨by omega,n⟩
  exact Or.inl fun _ v => c.visits term uniform u v (mt Or.inl n) (mt Or.inr n) l d

end Braid
end NR15.Flag.Ordered.TF
