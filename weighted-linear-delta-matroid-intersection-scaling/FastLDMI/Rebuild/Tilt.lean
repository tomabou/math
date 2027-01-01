import FastLDMI.Rebuild.Run

/-!
# Distance-sensitive price bounds

Add the same quantity to the two weights at each index. This keeps
every comparison inside a location unchanged. For a cross contact the
difference of the two offsets is charged as well. Multiplication and
the determinant criterion for inversion hold for these weights too.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
open Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype I] [DecidableEq I]
  {A B L M : Matrix V V K} {U R : Change V K} {q r s d : V → ℤ}
  {g : V → I} {C : Changes g K}

def tilt (q d : V → ℤ) : H V → ℤ := Sum.elim (q+d) (-q+d)

omit [Fintype V] in
theorem tilt_slide (e : Respects (-q+d) (q+d) B) :
    Respects (tilt q d) (tilt q d) (slide B) := by
  rintro (i|i) (j|j) n
  · exact Respects.one (q+d) n
  · exact (n rfl).elim
  · exact e n
  · exact Respects.one (-q+d) n

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem tilt_weave (k : ∀ i j, g i = g j → d i = d j)
    (e : Respects (price q) (price r) (weave g C)) :
    Respects (tilt q d) (tilt r d) (weave g C) := by
  intro x y z
  have t := e z
  induction x using allH g with
  | h i x =>
    induction y using allH g with
    | h j y =>
      have p : j = i := by by_contra a; exact z (weave_off g C a _ _)
      subst j
      have b (x y : Part g i) : d x.val = d y.val :=
        k _ _ (x.property.trans y.property.symm)
      rcases x with x|x <;> rcases y with y|y <;>
        simp only [tilt,here,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,
          Pi.add_apply,b x y,price] at t ⊢ <;> exact add_le_add_left t _

theorem Horizontal.unit (h : Horizontal R) (u : Iso R) : IsUnit (zBlock R).det := by
  rw [unit_iff]
  intro x e
  have y : R *ᵥ Sum.elim x 0 = 0 :=
    pos_mom (by rw [z_apply,e]; rfl) (h _ rfl)
  have f := Matrix.mulVec_injective_iff_isUnit.mpr (R.isUnit_iff_isUnit_det.mpr u.unit)
  exact congrArg pos (f (y.trans (mulVec_zero _).symm))

theorem Horizontal.contact (h : Horizontal R) (u : Iso R)
    (v : Respects (tilt q d) (tilt r d) (slide B * R))
    (e : ∑ i, q i = ∑ i, r i) : Respects (-q+d) (q+d) B := by
  have z : zBlock (slide B * R) = zBlock R := by
    apply Matrix.ext_of_mulVec_single
    intro x
    rw [← z_apply,← z_apply,← mulVec_mulVec,slide_mv]; rfl
  have f : Respects (q+d) (r+d) (zBlock R) := by
    rw [← z]; intro i j n; exact @v (inl i) (inl j) n
  have b : Respects (-q+d) (r+d) (B * zBlock R) := by
    rw [← h.zero]; intro i j n; exact @v (inr i) (inl j) n
  have y := b.mul (f.inv (by simp only [Pi.add_apply,sum_add_distrib,e]))
  rwa [Matrix.mul_assoc,mul_nonsing_inv _ (h.unit u),Matrix.mul_one] at y

theorem tilt_merge (b : Between g B) (a : Alt A) (m : ∀ i, Iso (C i))
    (e : Preserves q r (slide B * weave g C * (slide A)⁻¹))
    (w : Horizontal (slide B * weave g C * (slide A)⁻¹))
    (j : ∑ i, q i = ∑ i, r i) (k : ∀ i t, g i = g t → d i = d t)
    (f : Respects (-r) r A) (l : Respects (-r+d) (r+d) A) :
    Respects (-q+d) (q+d) B := by
  have t := Preserves.left e (slide_preserves a f).inv rfl
  obtain ⟨p,_⟩ := b.descend m t
  have y := (tilt_weave k (weave_preserves g p).filtered).mul (tilt_slide l.neg)
  have g := w.contact (B := -B) (d := d) (q := q) (r := r) e.toIso (by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,slide_mul,neg_add_cancel,slide_zero,
      Matrix.one_mul,slide_inv]; exact y) j
  simpa using g.neg

end
end FastLDMI.Polar
