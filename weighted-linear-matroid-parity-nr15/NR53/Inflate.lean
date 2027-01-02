import NR53.DualTest

/-! A second perturbation doubles the certificate first.
A site may then be moved by one even when its neighbor also moves. -/
set_option autoImplicit false
namespace NR53.Locations
open Finset
variable {r e v : ℕ} {D : Prices r e} {G : Locations r e v} {u : Fin v → ℕ}

theorem Fits.stretched (g : G.Fits D) : G.Fits D.stretch where
  same x y eq i h := g.same x y eq i (fun z => h (by simp [Prices.stretch,z]))
  positive k i hi := by simpa [Prices.stretch] using g.positive k i hi
  separate := g.separate
  proper := g.proper

theorem Fits.binary (g : G.Fits D) (small : ∀ k, u k ≤ 1) :
    G.Legal D.stretch u := by
  let f := fun (b : Bool) k => if G.color k = b then u k else 0
  have le (b : Bool) : G.Legal D (f b) := by
    apply g.legal
    · intro k l h j
      unfold f at h j
      split at h <;> [skip; omega]
      split at j <;> [skip; omega]
      exact (show G.color k = b by assumption).trans (show G.color l = b by assumption).symm
    · intro k i hi
      have := g.positive k i hi
      have := small k
      unfold f; split <;> omega
  intro i
  have eq : G.drop u i = G.drop (f false) i + G.drop (f true) i := by
    unfold drop
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    cases h : G.color k <;> simp [f,toll,h]
  change _ ≤ 2*D.len i
  rw [eq,two_mul]
  exact Nat.add_le_add (le _ _) (le _ _)

theorem Fits.both {F : Type} [Field F] {p : ℕ}
    {A : Mat F r p} {w : Fin p → ℤ} {P : Selection r} {B Z : Selection p}
    (g : G.Fits D) (h : Cleared A w D B P Z) (small : ∀ k, u k ≤ 1) :
    Weak A (fun i => 2*w i + if i ∈ Z then 0 else 2) (G.move D.stretch u) := by
  refine ⟨?_,?_⟩
  · intro i t
    apply h.weak.odd i
    intro z
    exact t (by simp [move,Prices.stretch,z])
  intro i x y nz
  have b := h.weak.localBound i x y nz
  change 2*D.price x + u (G.site x) + (2*D.price y + u (G.site y)) +
    (G.move D.stretch u).dist x y ≤ _
  by_cases eq : G.site x = G.site y
  · rw [g.stretched.kept _ eq]
    have a := small (G.site x)
    have c := small (G.site y)
    rw [g.zero eq] at b
    by_cases z : i ∈ Z
    · have := h.strict _ z _ _ nz (g.same x y eq)
      rw [ite_eq_left z]; omega
    · rw [ite_eq_right z]; omega
  · have t := g.stretched.cross eq (g.binary small)
    rw [Prices.twice] at t
    split <;> omega

end NR53.Locations
