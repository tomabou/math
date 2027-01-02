import NR15.Flag.RatioBucket

/-! Separate the order intervals and the at most four exceptional
price groups. Order intervals are pairwise disjoint at each layer. -/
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

def payByPrice (price : J → ℤ) (α β : ℤ) (j : ℕ) :=
  Ratio.priced c.stack.1 j α β (price (c.route.entry j))

def lane (price : J → ℤ) (α β : ℤ) (L j : ℕ) :=
  Ratio.ready c.stack.1 j L ∧ ¬ c.payByPrice price α β j

theorem separates {k : ℕ} (u : k < c.stack.1) (d : j < k) :
    ord (c.item (c.last j)) < ord (c.route.entry k) := by
  have v : j+1 < c.stack.1 := by omega
  have h := (c.window (c.ends (by omega : j < c.stack.1)).1 v
    (c.ends (by omega : j < c.stack.1)).2).2
  rcases (Nat.succ_le_of_lt d).eq_or_lt with e|e
  · subst k; exact h
  exact h.trans (c.ordered _ _ (c.entries.lt e u) (c.entries.bounds _ u))

theorem disjoint {k : ℕ} (u : j < c.stack.1) (v : k < c.stack.1)
    (p : c.within j a) (q : c.within k a) : j = k := by
  rcases lt_trichotomy j k with t|t|t
  · exact ((c.separates v t).not_ge (q.1.trans p.2)).elim
  · exact t
  exact ((c.separates u t).not_ge (p.1.trans q.2)).elim

include term uniform in
theorem visits_lane (u : j < c.stack.1) (v : c.within j a) (l : 0 < L)
    (m : c.lane price α β L j) : Visit K h f w tip ord pos price α β a L := by
  have z : L ≤ max 1 (c.depth j) := m.1.1
  by_cases y : L ≤ c.depth j
  · exact Or.inl (c.cross term u v l y)
  have n : Ratio.edge c.stack.1 j = 0 := show c.depth j = 0 by omega
  exact c.visits term uniform u v (fun q => m.2 ⟨n,Or.inl q⟩) (fun q => m.2 ⟨n,Or.inr q⟩) l z

theorem by_price (u : c.payByPrice price α β j)
    (e : price a = price (c.route.entry j)) : price a = α ∨ price a = β := e.symm ▸ u.2

end Braid
end NR15.Flag.Ordered.TF
