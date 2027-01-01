import FastLDMI.Rebuild.Partial

/-!
# Determining the correction during the downward pass

The alternating diagonal is zero. Thus moving an allowed self
interaction from the top to the bottom cannot violate a price bound.
At the root the remaining horizontal graph determines the correction.
-/

open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {P : Rep V K} {A B N : Change V K} {L M Z : Matrix V V K}
  {q r s : V → ℤ} {J : Finset V} {i h k : V} {l : ℤ}

omit [Fintype V] in
theorem slide_down (a : Alt Z) (w : 0 ≤ l)
    (p : Respects (-grow q k l) (grow q k l) Z) : Respects (-q) q Z := by
  intro i j n
  have y := p n
  have d := a.ne n
  rw [Pi.neg_apply,grow,grow] at y
  rw [Pi.neg_apply]
  split_ifs at y <;> first | omega | grind

theorem ModAlong.restore (m : ModAlong q k r h l A) (w : 0 ≤ l)
    (e : Preserves (grow q k l) (grow r h l) A) : Along q k r h l A := by
  obtain ⟨Z,b,g⟩ := m
  have x := Preserves.left g.high e rfl
  have d := slide_down b w ((slide_filter ..).mp x.filtered)
  exact ⟨Preserves.right g.base (slide_preserves b d) rfl,e⟩

theorem ModAlong.add (m : ModAlong q k r h l A) (a : Alt M) :
    ModAlong q k r h l (slide M * A) := by
  obtain ⟨Z,b,g⟩ := m
  refine ⟨Z-M,Star.alt_of_quad (fun x => by
    rw [sub_mulVec,dotProduct_sub,Star.alternating b,Star.alternating a,sub_zero]),?_⟩
  rw [← Matrix.mul_assoc,slide_mul,sub_add_cancel]; exact g

theorem ModAlong.basis (m : ModAlong q k r h l A) (b : Compatible s q L)
    {j : V} (v : Compatible (grow s j l) (grow q k l) L) :
    ModAlong s j r h l (Polar.basis L * A) := by
  obtain ⟨Z,a,g⟩ := m
  have f : Along s j r h l (Polar.basis L * (slide Z * A)) :=
    ⟨b.preserves.mul g.base,v.preserves.mul g.high⟩
  rw [← Matrix.mul_assoc,basis_slide b.unit,Matrix.mul_assoc] at f
  refine ⟨_,Star.alt_of_quad ?_,f⟩
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating a]

def Horizontal (A : Change V K) := ∀ x, mom x = 0 → mom (A *ᵥ x) = 0

theorem Horizontal.zero (t : Horizontal A) (M : Matrix V V K) :
    pBlock (slide M * A) = M * zBlock A := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← p_apply,← mulVec_mulVec,slide_mv]
  change M *ᵥ pos (A *ᵥ Sum.elim _ _) + mom (A *ᵥ Sum.elim _ _) = _
  rw [z_apply,t _ rfl,add_zero,mulVec_mulVec]

theorem ModSlide.horizontal (m : ModSlide q r A) (t : Horizontal A)
    (e : ∑ i, q i = ∑ i, r i) : Preserves q r A := by
  obtain ⟨Z,a,b⟩ := m
  have m : Respects (-q) r (pBlock (Polar.slide Z * A)) := by
    intro i j e; exact @b.filtered (inr i) (inl j) e
  have v : IsUnit (zBlock A).det := by
    rw [unit_iff]
    intro x e
    have y : A *ᵥ Sum.elim x 0 = 0 :=
      pos_mom (by rw [z_apply,e]; rfl) (t _ rfl)
    have i := (show ModSlide q r A from ⟨Z,a,b⟩).iso.unit
    have f := Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr i)
    exact congrArg pos (f (y.trans (mulVec_zero _).symm))
  have y : Respects q r (zBlock A) := by
    intro i j n
    have u : zBlock (Polar.slide Z * A) = zBlock A := by
      apply Matrix.ext_of_mulVec_single
      intro x
      rw [← z_apply,← z_apply,← mulVec_mulVec,slide_mv]; rfl
    apply @b.filtered (.inl i) (.inl j)
    change zBlock (Polar.slide Z * A) i j ≠ 0
    rw [u]; exact n
  have k := y.inv e
  rw [t.zero] at m
  have f := m.mul k
  rw [Matrix.mul_assoc,mul_nonsing_inv _ v,Matrix.mul_one] at f
  exact Preserves.right b (slide_preserves a f) rfl

end
end FastLDMI.Polar
