import NR15.Flag.PalePair

/-! The local full and upper span guarantees need not assume that
a pivot column was found. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 Finset Submodule
open scoped Classical
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
  {r : I → ℕ} {a b : I → F} {f : I → Prop} {i j k : I}
  {u v : V} {P : Submodule F V}

namespace Picked
variable (q : Picked r f a b i j) (w : ∀ k, col u v a b k ≠ 0 → f k)
include q w

omit q w in
theorem active (t : col u v a b k ≠ 0) : live a b k := by
  by_contra! p
  unfold live at p
  push Not at p
  exact t (by simp [col,p.1,p.2])

theorem upper (e : r i < r k) : col u v a b k ∈ P := by
  by_cases t : col u v a b k = 0
  · rw [t];exact zero_mem _
  exact (e.not_ge (q.initial k (w _ t) (active t)).2).elim

theorem later (e : r j < r k) (m : col u v a b i ∈ P) : col u v a b k ∈ P := by
  by_cases t : col u v a b k = 0
  · rw [t];exact zero_mem _
  exact one (q.initial k (w _ t) (active t)).1
    (by_contradiction fun h => e.not_ge (q.next k (w _ t) h).2) m

theorem all (k : I) (m : col u v a b i ∈ P) (n : col u v a b j ∈ P) : col u v a b k ∈ P := by
  by_cases t : col u v a b k = 0
  · rw [t];exact zero_mem _
  by_cases l : det a b i k = 0
  · exact one (q.initial k (w _ t) (active t)).1 l m
  exact two (q.next k (w _ t) l).1 m n _
end Picked
end NR15.Flag.Ordered.Pale
