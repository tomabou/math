import NR15.Root.HighSweep

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Range
variable {F : Type} [Field F] [DecidableEq F] {r e p : ℕ}
  {D : Prices r e} {w : Fin p → ℤ} {A B : Mat F r p} {i : Fin p} {x y z o a b : Fin r}

structure Strong (D : Prices r e) (B : Mat F r p) (v : Fin p × Bool → ℤ) : Prop where
  pair : ∀ i l m x y, B x (i,l) ≠ 0 → B y (i,m) ≠ 0 →
    2*diameter D x y ≤ v (i,l) + v (i,m)

theorem Strong.contact {v : Fin p × Bool → ℤ} (h : Strong D B v) (i : Fin p × Bool)
    (nz : B x i ≠ 0) : 0 ≤ Legs.rowPrice D x + v i := by
  rcases i with ⟨i,l⟩
  have := h.pair _ _ _ _ _ nz nz
  rw [diameter,Prices.dist_self] at this
  unfold Legs.rowPrice
  omega

theorem prepare {q f : Fin p → Fin r} (u : D.Nested) (h : Weak A w D)
    (v : ∀ i, Far A D i o (q i)) (s : ∀ i, Far A D i (q i) (f i)) :
    let c := fun j : Fin p × Bool => pay D w j.1 (q j.1) (f j.1) j.2
    Axial A w (Legs.table A q) (Legs.rowPrice D) c ∧ Strong D (Legs.table A q) c := by
  intro c
  have t : Strong D (Legs.table A q) c := by
    constructor
    intro i l m a b g k
    simp only [Legs.table,Matrix.of_apply] at g k
    have j := Legs.supported g
    have w := Legs.supported k
    refine bound u h (v i) (s i) l m j w ?_ ?_
    · intro e; subst l; exact Legs.two ((v i).live _ j) g
    intro e; subst m; exact Legs.two ((v i).live _ j) k
  refine ⟨⟨Legs.plane_eq _ _,?_,fun _ j x => t.contact j x⟩,t⟩
  intro i; simp [c,pay]

/-- A location certificate consists of coordinates, one per row. -/
def Carries (D : Prices r e) (B : Mat F r p) (v : Fin p × Bool → ℤ)
    (R : Fin p → Fin r → ℤ) :=
  ∀ i l x, B x (i,l) ≠ 0 → ∀ z,
    |2*D.dist z x - R i z| ≤ Legs.rowPrice D x + v (i,l)

theorem Strong.carries {v : Fin p × Bool → ℤ} (h : Strong D B v) :
    ∃ R, Carries D B v R := by
  have existsCoord (i : Fin p) (z : Fin r) :
      ∃ t : ℤ, ∀ x l, B x (i,l) ≠ 0 → |2*D.dist z x - t| ≤ Legs.rowPrice D x + v (i,l) := by
    let S := univ.filter (fun j : Fin r × Bool => B j.1 (i,j.2) ≠ 0)
    by_cases f : S.Nonempty
    · let U := fun j : Fin r × Bool => 2*D.dist z j.1 + (Legs.rowPrice D j.1 + v (i,j.2))
      obtain ⟨⟨y,m⟩,a,c⟩ := S.exists_min_image U f
      refine ⟨U (y,m),?_⟩
      intro x l j
      rw [abs_le]
      have t := c (x,l) (mem_filter.mpr ⟨mem_univ _,j⟩)
      have b := h.pair i l m x y j (mem_filter.mp a).2
      have k := D.dist_triangle z y x
      rw [D.dist_comm y x] at k
      unfold diameter at b
      simp only [U,Legs.rowPrice] at t ⊢
      omega
    exact ⟨0,fun x l j => False.elim (f ⟨(x,l),mem_filter.mpr ⟨mem_univ _,j⟩⟩)⟩
  choose R hr using existsCoord
  exact ⟨R,fun i l x g z => hr _ _ _ _ g⟩

end Range
end NR15.Root.High
