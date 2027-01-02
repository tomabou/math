import NR53.Rebase

/-! P.5 branch formation. Price-preserving entries in the pivot
change are used on the tight component. Higher price entries in
the accumulated change are used only on the full expression. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}

section
variable {p s : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)} {j : I} {f g : I → F}

theorem Exposure.rebase_at (h : Exposure p s w b x y)
    (q : ∀ i, f i ≠ 0 → p j ≤ p i ∧ s j = s i)
    (e : ∀ i, g i = if p j = p i then f i else 0) :
    Exposure p s w b (push (rebase j f) x) (push (rebase j g) y) := by
  apply h.transport
  intro i
  apply Exposure.vector
  · intro l r
    by_cases d : l = j
    · subst l; rw [rebase_same,dot_axis] at r; exact q i r
    rw [rebase_other d] at r
    have u : l = i := by
      by_contra v
      exact r (by simp [axis,v])
    subst l; exact ⟨le_rfl,rfl⟩
  · intro l
    by_cases d : l = j
    · subst l; rw [rebase_same,rebase_same,dot_axis,dot_axis,e]
    rw [rebase_other d,rebase_other d]
    by_cases u : l = i
    · subst l; simp
    · simp [axis,u]

variable [Fintype U] {E : R.Resolution} {k : H}

def outward (R : Hubs D H) (j : I) (f : I → F) : Ext F (I → F) →ₗ[F] (I → F) :=
  (rebase j f).comp (readout R f)

omit [Fintype U] in
theorem outward_eq (R : Hubs D H) (j : I) (f : I → F) (x : Ext F (I → F)) :
    outward R j f x =
      response (coord F j) (push (rebase j f) ((matrixForm D.form).C x)) :=
  (rebase_response f j _).symm

theorem outward_span (c : E.full k) (v : E.row k j ≠ 0)
    (A : H → Set (Ext F (I → F)))
    (m : ∀ h, E.together k h → Submodule.span F (A h) = Submodule.span F (virtuals R h))
    (z : I → F) :
    z ∈ Submodule.map (outward R j (E.row k)) (blends F A {h | E.together k h}) ↔
      (∀ i, ¬E.together k (R.ofAxis i) → z i = 0) ∧ z j = 0 := by
  have a : E.together k (R.ofAxis j) := by
    by_contra e
    exact v (E.supported k j e)
  rw [outward]
  have r : ∀ (X : Submodule F (Ext F (I → F))) (l : Ext F (I → F) →ₗ[F] (I → F))
      (a : (I → F) →ₗ[F] (I → F)), Submodule.map (a.comp l) X = (X.map l).map a := by
    intro X l u; ext z; constructor
    · rintro ⟨y,b,rfl⟩; exact ⟨_,⟨y,b,rfl⟩,rfl⟩
    · rintro ⟨_,⟨y,b,rfl⟩,rfl⟩; exact ⟨y,b,rfl⟩
  rw [r]
  constructor
  · rintro ⟨x,u,rfl⟩
    obtain ⟨b,y⟩ := (local_span E c A m _).mp u
    refine ⟨fun i h => ?_,(rebase_same _ _ _).trans y⟩
    rw [rebase_other (show i ≠ j by rintro rfl; contradiction),b i h]
  · rintro ⟨u,y⟩
    obtain ⟨x,g,q,r⟩ := rebase_project v z y
    refine ⟨x,(local_span E c A m _).mpr ⟨?_,g⟩,q⟩
    intro i h
    rw [r _ (by rintro rfl; contradiction),u i h]

end

/-! The parent has the same kind of virtual family as its children.
Subtracting a multiple of the empty choice isolates each direction. -/
section

def stars (F : Type) [Field F] (j : I) (S : Set I) : Set (Ext F (I → F)) :=
  {x | x = 1 ∨ ∃ i ∈ S, i ≠ j ∧ x = basisElt F i * basisElt F j}

theorem in_stars (j : I) (S : Set I) (z : I → F) (q : ∀ i ∉ S, z i = 0) :
    basisElt F j * gen F z ∈ Submodule.span F (stars F j S) := by
  have e : z = ∑ i, z i • axis F i := by
    ext i; exact (embed_at (f := id) Function.injective_id z i).symm
  rw [e,map_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,mul_smul_comm]
  by_cases u : i ∈ S
  · apply Submodule.smul_mem
    by_cases h : i = j
    · subst i; rw [basisElt,gen_self]; exact Submodule.zero_mem _
    rw [basisElt,gen_swap]
    exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨i,u,h,rfl⟩))
  · rw [q _ u,zero_smul]; exact Submodule.zero_mem _

def branch (_R : Hubs D H) (j : I) (f : I → F) :
    Ext F (I → F) →ₗ[F] Ext F (I → F) :=
  (focus j).comp ((push (rebase j f)).toLinearMap.comp (matrixForm D.form).C)

theorem branch_apply (R : Hubs D H) (j : I) (f : I → F) (x : Ext F (I → F)) :
    branch R j f x =
      vac ((matrixForm D.form).C x) • 1 + basisElt F j * gen F (outward R j f x) := by
  rw [outward_eq,branch,LinearMap.comp_apply,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,focus_def,vac_push]

theorem branch_one (R : Hubs D H) (j : I) (f : I → F) :
    branch R j f 1 = 1 := by
  rw [branch,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    Form.one,map_one,focus_empty]

variable [Fintype U] {E : R.Resolution} {k : H} {j : I}

theorem branch_span (c : E.full k) (v : E.row k j ≠ 0)
    (A : H → Set (Ext F (I → F)))
    (m : ∀ h, E.together k h → Submodule.span F (A h) = Submodule.span F (virtuals R h)) :
    Submodule.map (branch R j (E.row k)) (blends F A {h | E.together k h}) =
      Submodule.span F (stars F j {i | E.together k (R.ofAxis i)}) := by
  let T := {i | E.together k (R.ofAxis i)}
  let X := blends F A {h | E.together k h}
  let Y := X.map (branch R j (E.row k))
  have o : (1 : Ext F (I → F)) ∈ Y :=
    ⟨1,(Mix.empty _).member,branch_one _ _ _⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x,u,rfl⟩
    rw [branch_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (in_stars j T _ ((outward_span c v A m _).mp ⟨x,u,rfl⟩).1)
  · rintro _ (rfl|⟨i,q,e,rfl⟩)
    · exact o
    have a : axis F i ∈ Submodule.map (outward R j (E.row k)) X := by
      apply (outward_span c v A m _).mpr
      refine ⟨fun l u => ?_,by simp [axis,Ne.symm e]⟩
      have w : l ≠ i := by rintro rfl; exact u q
      simp [axis,w]
    obtain ⟨x,u,y⟩ := a
    have z : branch R j (E.row k) x ∈ Y := ⟨x,u,rfl⟩
    rw [branch_apply,y] at z
    have a := Y.sub_mem z (Y.smul_mem (vac ((matrixForm D.form).C x)) o)
    rw [add_sub_cancel_left] at a
    rw [basisElt,basisElt,gen_swap]
    exact Y.neg_mem a

end

end NR53.Wedge
