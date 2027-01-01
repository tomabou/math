import WLMI.Extension.BinaryWords
import WLMI.Extension.Products
import WLMI.Products.PriceScaling
import WLMI.Height.Sampling

/-! # Every rational tape supplies valid alphabets at all three methods -/
noncomputable section
namespace WLMI.Uniform.Rational
open WLMI.Flag Height Scalar Design PivotBits
variable {r n d l b t : ℕ} {x : Input ℚ r n}

theorem read_height
    (hA : Table rational (Matrix.of x.1) b)
    (hB : Table rational (Matrix.of x.2.1) b) :
    Letters rational (readAll x) (b+b) := by
  obtain ⟨e,he,he',hv⟩ := ((joint_cells _).mpr hA).both ((joint_cells _).mpr hB)
  refine ⟨e,he,he',fun i => hv _ ?_⟩
  unfold readAll Half.join
  cases finSumFinEquiv.symm i with
  | inl j => exact .inl ⟨(finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2,rfl⟩
  | inr j => exact .inr ⟨(finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2,rfl⟩

theorem mixed_height (z : Coins r n) (l : ℕ)
    (hA : Table rational (Matrix.of x.1) b)
    (hB : Table rational (Matrix.of x.2.1) b) :
    Letters rational (letter (randomWord l x z)) (l*(b+b+(r*n+r*n))+l) := by
  unfold randomWord nudge
  split
  · have hr := Letters.radix l
    obtain ⟨u,hu,hs,hv⟩ := hr
    have he : Scalar.basis (2:ℚ) l = radix ℚ l := rfl
    rw [he]
    exact ⟨u,hu,rational.mono (Nat.le_add_left ..) hs,
      fun i => rational.mono (Nat.le_add_left ..) (hv i)⟩
  · exact (read_height (x:=x) hA hB).subsetPowers z l

theorem random_ok (x : Input ℚ r n) (z : Coins r n) (l : ℕ) :
    Distinct (randomWord l x z) :=
  BinaryWords.adjusted _ _

theorem random_program (x : Input ℚ r n) (z : Coins r n) (l : ℕ) :
    Distinct (((randomCode l).program.run (x,z)).1) := by
  rw [((randomCode l).spec (x,z)).1]
  exact random_ok x z l

attribute [local instance] irreducible

/-- The validator theorem for the actual formula chosen at each method.
All tapes are covered, even when a following algorithmic test fails. -/
theorem all_formulas (x : Input ℚ r n) (z : Coins r n) (c : Uniform.Ticket (d+1))
    (F : Factory) (ht : F.size ≤ t) (hl : 0 < l) (he : t ≤ l) (hd : l ≤ d+1) :
    letI := fieldVecDec (generator c).b
    Design.Valid (F.Npos t) (F.bounds t) (F.find t hl (radix ℚ l)) ∧
    Design.Valid (F.Npos t) (F.bounds t) (F.find t hl (randomWord l x z)) ∧
    Design.Valid (F.Npos t) (F.bounds t) (F.find t hl (letters (generator c).b hd)) := by
  let _ := fieldVecDec (generator c).b
  exact ⟨F.valid (K:=ℚ) ht hl he ⟨_,(Room.of_char_zero (K:=ℚ) l).distinct⟩,
    F.valid (K:=ℚ) ht hl he ⟨_,random_ok x z l⟩,
    F.valid (K:=FieldVec (generator c).b) ht hl he ⟨_,Scalar.unique hd⟩⟩

end WLMI.Uniform.Rational
