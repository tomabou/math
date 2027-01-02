import NR15.Root.Loop
import NR15.Root.Loops

/-! A group exposes a response independently of the complementary
direction on its own side. For a hub-only group that direction may
choose the arm. For a hyperplane group it merely changes the scale. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew Matrix Finset
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I]
  {K : Matrix I I F} {A : H → Finset I} {W : H → (I → F) → Prop}
  {P : H → Finset I → Prop} {σ : Equiv.Perm H}

def Opens (K : Matrix I I F) (A : Finset I) (W : (I → F) → Prop)
    (P : Finset I → Prop) :=
  ∀ z, (∃ x, W x ∧ z ⬝ᵥ x ≠ 0) → ∃ x, W x ∧ z ⬝ᵥ x ≠ 0 ∧
    ∀ d, (∃ i ∈ A, d i ≠ 0) → (∀ y, W y → d ⬝ᵥ y = 0) →
      ∃ (V : Type) (_ : Fintype V) (f : V → I) (w : V → F),
        univ.image f ⊆ A ∧ P (univ.image f) ∧ x = embed f w ∧
        Line (K.submatrix f f) (d ∘ f) w ∧ (∃ i, d (f i) ≠ 0) ∧
        ∀ y, (d ∘ f) ⬝ᵥ y = 0 → W (embed f y)

def edge (K : Matrix I I F) (A : H → Finset I) (W : H → (I → F) → Prop) (i j : H) :=
  i ≠ j ∧ ∃ k ∈ A j, ∃ x, W i x ∧ K k ⬝ᵥ x ≠ 0

def Separate (K : Matrix I I F) (W : H → (I → F) → Prop) :=
  ∀ i j, i ≠ j → ∀ x y, W i x → W j y → x ⬝ᵥ K *ᵥ y = 0

section
variable [Fintype H] [DecidableEq H]
  (k : Alt K) (a : ∀ i, Opens K (A i) (W i) (P i))
  (s : Separate K W)
  (p : ∀ i j, edge K A W i j ↔ σ i = j)
include k a s p

theorem close_loop :
    ∃ X : H → Finset I, (∀ i, (X i : Finset I) ⊆ A i ∧ P i (X i) ∧ (X i).Nonempty) ∧
      Schur.Nonsingular K (univ.biUnion X) := by
  classical
  have turn (i) := (p i (σ i)).mpr rfl
  have step (i) : ∃ x, W i x ∧ (∃ j ∈ A (σ i), (K *ᵥ x) j ≠ 0) ∧
      ∀ d, (∃ j ∈ A i, d j ≠ 0) → (∀ y, W i y → d ⬝ᵥ y = 0) →
        ∃ (V : Type) (_ : Fintype V) (f : V → I) (w : V → F),
          univ.image f ⊆ A i ∧ P i (univ.image f) ∧ x = embed f w ∧
          Line (K.submatrix f f) (d ∘ f) w ∧ (∃ j, d (f j) ≠ 0) ∧
          ∀ y, (d ∘ f) ⬝ᵥ y = 0 → W i (embed f y) := by
    obtain ⟨_,j,u,v⟩ := turn i
    obtain ⟨x,o,t,f⟩ := a i _ v
    exact ⟨x,o,⟨j,u,t⟩,f⟩
  choose x w reach land using step
  let d := fun i => K *ᵥ x (σ.symm i)
  have incoming (i) : ∃ j ∈ A i, d i j ≠ 0 := by
    simpa only [d,Equiv.apply_symm_apply] using reach (σ.symm i)
  have kill (i) (y) (hy : W i y) : d i ⬝ᵥ y = 0 := by
    have n : i ≠ σ.symm i := fun e => (turn i).1
      ((congrArg σ e).trans (σ.apply_symm_apply i)).symm
    rw [dotProduct_comm]
    exact s _ _ n _ _ hy (w _)
  choose V instances f t sub pos xt line present confined using
    fun i => land i _ (incoming i) (kill i)
  let B := fun i j => K.submatrix (f i) (f j)
  let u := fun a : Σ i, V i => f a.1 a.2
  let c := fun i => d i ∘ f i
  have eq : fields B = K.submatrix u u := rfl
  have h : Loop B c t σ := by
    refine ⟨by rw [eq]; exact Binary.restricted k u,fun i => (turn i).1,line,?_,?_,?_⟩
    · intro i j n y z e g
      change y ⬝ᵥ K.submatrix (f i) (f j) *ᵥ z = _
      rw [← embed_pair]
      exact s _ _ n _ _ (confined _ _ e) (confined _ _ g)
    · intro i j n r y
      change t i ⬝ᵥ K.submatrix (f i) (f j) *ᵥ y = _
      rw [← embed_pair,← xt,k.skew,dotProduct_comm,dot_embed]
      have e : (K *ᵥ x i) ∘ f j = 0 := by
        funext b
        by_contra m
        exact r ((p i j).mp ⟨n,f j b,sub _ (mem_image_of_mem _ (mem_univ b)),x i,w i,m⟩)
      rw [e,zero_dotProduct,neg_zero]
    intro i
    obtain ⟨j,e⟩ := present (σ i)
    refine ⟨axis F j,?_⟩
    change t i ⬝ᵥ K.submatrix (f i) (f (σ i)) *ᵥ axis F j ≠ 0
    rw [← embed_pair,← xt,k.skew,dotProduct_comm,dot_embed,dot_axis,neg_ne_zero]
    simpa only [Function.comp_apply,d,Equiv.symm_apply_apply] using e
  let X := fun i => univ.image (f i)
  have range : Set.range u = (univ.biUnion X : Finset I) := by
    ext i; simp [X,u]
  have r := h.regularity
  rw [eq,range_regular,range] at r
  refine ⟨X,fun i => ⟨sub i,pos i,?_⟩,r.2⟩
  obtain ⟨j,_⟩ := present i
  exact ⟨_,mem_image_of_mem _ (mem_univ j)⟩

end
end NR15.Root.Path
