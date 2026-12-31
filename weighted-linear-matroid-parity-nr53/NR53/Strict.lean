import NR53.Isolated

/-! Passing from the scalar equality test on required columns to the
minor-wise hypotheses used for counting and shortening. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Neat
open Matrix Finset
variable {F : Type} [Field F] {r p h e : ℕ}
  {A : Mat F (r+h+h) (p+h)} {D : Prices (r+h+h) e} {w : Fin p → ℤ}

theorem real_row (a : Neat A) (j : Fin p) {x : Fin (r+h+h)}
    (hx : x ∈ tailSet (r+h) h) (b : Bool) : A x (Fin.castAdd h j,b) = 0 := by
  obtain ⟨i,rfl⟩ := tail_iff.mp hx
  by_contra nz
  exact front_skip h j ((a.own i _ b nz).symm ▸ tail_mem p i)

theorem one (a : Neat A) (i : Fin (p+h)) (x y : Fin (r+h+h))
    (nz : minor2 A i x y ≠ 0) :
    ind (tailSet (r+h) h) x + ind (tailSet (r+h) h) y = ind (tailSet p h) i := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := p) (n := h)).surjective i
  rcases j with j|j
  · change minor2 A (Fin.castAdd h j) x y ≠ 0 at nz
    have hx : x ∉ tailSet (r+h) h := fun h => nz (by simp [minor2,a.real_row j h])
    have hy : y ∉ tailSet (r+h) h := fun h => nz (by simp [minor2,a.real_row j h])
    simp [ind,hx,hy]
  · change minor2 A (Fin.natAdd p j) x y ≠ 0 at nz
    have off (z) (t : A z (Fin.natAdd p j,false) ≠ 0) : z ∉ tailSet (r+h) h := by
      intro hz
      obtain ⟨k,rfl⟩ := tail_iff.mp hz
      exact t (a.blank k _)
    rcases a.oriented j x y nz with ⟨rfl,t⟩|⟨rfl,t⟩ <;> simp [ind,off _ t]

theorem cleared {J} (a : Neat A) (weak : Weak A (Extra.pay h w) D)
    (full : CompletePairs A J) (eq : Weak.lower D = cost (Extra.pay h w) J)
    (done : D.face (required A) = 0) :
    Cleared A (Extra.pay h w) D J (tailSet (r+h) h) (tailSet p h) := by
  refine ⟨weak,full,eq,a.one,?_⟩
  intro i hi x y nz _
  have bound := weak.localBound i x y nz
  have d : 0 ≤ D.dist x y := D.nonneg _ _
  apply lt_of_le_of_ne (by omega)
  obtain ⟨j,rfl⟩ := tail_iff.mp hi
  rw [Extra.pay_last]
  intro e
  have z (x) (ex : D.price x + D.price (Fin.natAdd (r+h) j) = 0) :
      A x (Fin.natAdd p j,false) = 0 := by
    have u := congrArg (fun M : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F =>
      M x (Fin.natAdd (r+h) j)) done
    simpa only [Prices.face,of_apply,ex,ite_true,required_last,Matrix.zero_apply] using u
  rcases a.oriented j x y nz with ⟨rfl,t⟩|⟨rfl,t⟩
  · exact t (z x e)
  · exact t (z y (by omega))

end NR53.Neat
