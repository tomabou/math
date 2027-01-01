import FastLDMI.Repair.Attain

/-!
# Independence of the enumeration of a subtree

A comparison is uniquely determined by the two readout matrices
and the pivot set. Its scalar filtration inequalities therefore
transport to any other enumeration of exactly the same axes.
-/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arbor
open Polar
noncomputable section
variable {V K U W : Type} [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [Fintype W] [DecidableEq W] {P Q : Input V K} {C : V → Prop}
  {e : U → V} {f : W → V} {q r : V → ℤ} {L M : Matrix V V K} {D : Finset V}

abbrev both (p : U ≃ W) : H U ≃ H W := Equiv.sumCongr p p

theorem screen_reindex (p : U ≃ W) (L A : Matrix W W K) :
    (screen L A).submatrix (both p) (both p) =
      screen (L.submatrix p p) (A.submatrix p p) := by
  have a : (basis L).submatrix (both p) (both p) = basis (L.submatrix p p) := by
    ext (i|i) (j|j) <;> simp [Polar.basis,both,inv_submatrix_equiv]
  have b : (slide (-A)).submatrix (both p) (both p) = slide (-(A.submatrix p p)) := by
    ext (i|i) (j|j) <;> simp [slide,both,one_apply]
  rw [screen,screen,← submatrix_mul_equiv _ _ _ (both p),a,b]

theorem turn_reindex (p : U ≃ W) (g : ∀ i, f (p i) = e i) (K : Type) [Field K]
    (D : Finset V) :
    (turn K (partOf f D)).submatrix (both p) (both p) = turn K (partOf e D) := by
  have h (i : H U) : changeAt (partOf f D) (both p i) = both p (changeAt (partOf e D) i) := by
    rcases i with i|i <;> by_cases u : e i ∈ D <;> simp [both,changeAt,g,u]
  ext i j
  simp only [turn,submatrix_apply,id_eq,h,one_apply,(both p).injective.eq_iff]

def contrast (P Q : Input V K) (e : U → V) (L M : Matrix V V K) (D : Finset V) :=
  Table.compare (screen (M.submatrix e e) (Q.mat.submatrix e e))
    (screen (L.submatrix e e) (P.mat.submatrix e e)) (partOf e D)

theorem contrast_reindex (p : U ≃ W) (g : ∀ i, f (p i) = e i) :
    (contrast P Q f L M D).submatrix (both p) (both p) = contrast P Q e L M D := by
  unfold contrast Table.compare
  rw [← submatrix_mul_equiv _ _ _ (both p),← submatrix_mul_equiv _ _ _ (both p),
    ← inv_submatrix_equiv,turn_reindex p g,screen_reindex,screen_reindex]
  simp only [submatrix_submatrix,show f ∘ p = e from funext g]

theorem filtered_reindex (a : Span C e) (b : Span C f)
    (h : Respects (price (r ∘ f)) (price (q ∘ f)) (contrast P Q f L M D)) :
    Respects (price (r ∘ e)) (price (q ∘ e)) (contrast P Q e L M D) := by
  obtain ⟨p,g⟩ := a.equiv b
  rw [← contrast_reindex p g]
  intro i j n
  have y := @h (both p i) (both p j) n
  rcases i with i|i <;> rcases j with j|j <;> simpa [price,both,g] using y

end
end FastLDMI.Arbor
