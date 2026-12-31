import NR53.MetricMove

/-! W.3. The only constraints which can become invalid are exchanges
of two singletons at the same location. We prove necessity and sufficiency,
and use the same witness for reaching a new tie at an endpoint. -/
set_option autoImplicit false
namespace NR53.Locations
open Finset
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {u : Fin v → ℕ} {k : Fin v}

structure Local (G : Locations r e v) (A : Mat F r p)
    (B : Selection p) (S : Selection r) (k : Fin v)
    (J : Selection p) (T : Selection r) : Prop where
  aug : Augment A B S J T
  site : ∀ i ∈ S \ T, G.site i = k

def Allows (G : Locations r e v) (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (S : Selection r) (k : Fin v) (d : ℕ) :=
  ∀ J T, G.Local A B S k J T → 2*(d:ℤ) ≤ slack w D B S J T

theorem slack_two {x y : Fin r} (h : T ⊆ S) (ne : x ≠ y) (eq : S \ T = {x,y}) :
    slack w (G.move D u) B S J T =
      slack w D B S J T - u (G.site x) - u (G.site y) := by
  rw [slack_formula h,slack_formula h,eq]
  simp only [cost,sum_insert (show x ∉ ({y} : Selection r) by simpa using ne),
    sum_singleton,move]
  omega

theorem Local.coords (a : G.Local A B S k J T) :
    ∃ x y, x ≠ y ∧ S \ T = {x,y} ∧ G.site x = k ∧ G.site y = k := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp a.aug.2.2
  exact ⟨x,y,ne,eq,a.site x (by simp [eq]),a.site y (by simp [eq])⟩

theorem Local.slack_move (a : G.Local A B S k J T) :
    slack w (G.move D u) B S J T = slack w D B S J T - 2*(u k:ℤ) := by
  obtain ⟨x,y,ne,eq,hx,hy⟩ := a.coords
  rw [slack_two a.aug.2.1 ne eq,hx,hy]
  omega

theorem Local.tie (a : G.Local A B S k J T)
    (attain : slack w D B S J T = 2*(u k:ℤ)) :
    Tight A w (G.move D u) B S J T :=
  ⟨a.aug.1,a.aug.2.1,by rw [a.slack_move,attain,sub_self]⟩

theorem move_iff (g : G.Fits D) (hu : G.Legal D u)
    (h : Feasible A w D B S) :
    Feasible A w (G.move D u) B S ↔ ∀ k, G.Allows A w D B S k (u k) := by
  constructor
  · intro a k J T y
    have le := a.lower _ _ y.aug.2.1 y.aug.1
    have := (G.move D u).nonneg S T
    rw [y.slack_move] at le
    omega
  · intro a
    apply local_to_global h.basis (odd h.odd _ _)
    intro J T sub y cases
    have le := h.lower J T sub y
    rcases cases with zero|two
    · have z := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
      have eq := Subset.antisymm z sub
      subst T
      rw [Prices.between_self,slack_formula sub]
      rw [Prices.between_self,slack_formula sub] at le
      simpa [cost] using le
    obtain ⟨x,y',ne,eq⟩ := card_eq_two.mp two
    rw [Prices.dist_pair _ sub eq ne,slack_two sub ne eq]
    rw [Prices.dist_pair _ sub eq ne] at le
    by_cases c : G.site x = G.site y'
    · have localStep : G.Local A B S (G.site x) J T := by
        refine ⟨⟨y,sub,two⟩,?_⟩
        intro i hi
        rw [eq,mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl
        · rfl
        · exact c.symm
      have := a _ _ _ localStep
      rw [g.kept u c,← c]
      omega
    · have := g.cross c hu
      omega

end NR53.Locations
