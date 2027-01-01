import FastLDMI.Stability.Arrow

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}
  [Fintype I] [DecidableEq I] {g : V → I} {a : Heads g} {i j : I}

def Detect (R : Change V K) (h : V) (a : Heads g) (D : Changes g K) :=
  ∀ v, ¬ Flat R h v → ∃ P : Family g K, Valid a P ∧ (∀ i, Keeps (D i) (P i)) ∧
    ∀ u, On (direct g P) u → Flat R h u → polar u v = 0 → u = 0

theorem Detect.witness {D : Changes g K} (d : Detect R h a D) : Witness R h a := by
  intro v n
  obtain ⟨P,p,_,q⟩ := d v n
  exact ⟨P,p,q⟩

theorem Adj.weave {D : Changes g K} (w : ∀ i, Adj (D i)) :
    Adj (Bundle.weave g D) := by
  intro u v
  rw [polar_sum g,polar_sum g v]
  apply sum_congr rfl
  intro i _
  rw [weave_mv,weave_mv]
  apply w

theorem Detect.image {D : Changes g K} (w : Detect R h a D)
    (r : Iso R) (e : ∀ S : Rep V K, Plane S → Polar.Even S → Polar.Even (R * S))
    (s : Stays R h N) (c : Adj N) (n : ∀ x, N *ᵥ N *ᵥ x = 0)
    (o : ∀ P, (∀ i, Keeps (D i) (P i)) → ∀ u, On (direct g P) u → On (direct g P) (N *ᵥ u))
    (x : H V → K) : Flat R h (N *ᵥ x) := by
  by_contra y
  obtain ⟨P,p,q,t⟩ := w _ y
  obtain ⟨u,d,b,z⟩ := meet r h p e
  have a₀ := c (N *ᵥ u) x
  rw [n,polar0] at a₀
  have f := t _ (o P q u d) (s u b) a₀
  have a₁ := c u x
  rw [f,polar0] at a₁
  exact z (t _ d b a₁)

theorem Detect.split {D : Changes g K} (w : Detect R h a D)
    (r : Iso R) (e : ∀ S : Rep V K, Plane S → Polar.Even S → Polar.Even (R * S))
    (arr : ∀ k, Arrow (a k) (D k)) (d : D i ≠ 0) (neq : j ≠ i) :
    ¬ Stays R h (weave g D) := by
  intro s
  have im := w.image r e s (Adj.weave fun k => (arr k).adj)
    (by
      intro x
      apply eqH g
      intro l
      rw [weave_mv,weave_mv,atH_zero,(arr l).square])
    (by
      intro P q u m
      apply (on_iff ..).mpr
      intro l
      rw [weave_mv]
      exact (q l) _ ((on_iff ..).mp m l))
  obtain ⟨z,n⟩ := probe r h a j
  obtain ⟨P,p,q,t⟩ := w _ n
  obtain ⟨u,b,k⟩ := (arr i).adj.hits d (p i).1 (q i)
  have m : On (direct g P) (weave g D *ᵥ loneH g i u) := by
    apply (on_iff ..).mpr
    intro l
    rw [weave_mv]
    by_cases f : l = i
    · subst l; rw [atH_lone]; exact b
    rw [atH_lone_ne g f,mulVec_zero]
    exact On.zero _
  have f := t _ m (im _) (by
    rw [lone_test,weave_mv,atH_lone_ne g neq,mulVec_zero]
    simp [polar,energy])
  have q := congrArg (atH g i) f
  rw [weave_mv,atH_lone,atH_zero] at q
  exact k q

end
end FastLDMI.Stability
