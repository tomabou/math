import NR15.Root.Binary

/-! Subdivision of a physical choice into individually regular
blocks with zero or two singletons each. Masking uses NR53's
determinant grouping, so no Pfaffian sign convention is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Binary
open NR53 NR53.Skew Matrix Finset
variable {F I J E U : Type} [Field F] [Fintype I] [Fintype J]
  [Fintype E] [Fintype U] [DecidableEq I] [DecidableEq J]
  {K : Matrix I I F} {χ : I → Bool}

theorem perm (e : J ≃ I) : Regular (K.submatrix e e) ↔ Regular K := by
  rw [range_regular,Set.range_eq_univ.mpr e.surjective,and_iff_right e.injective]
  exact ⟨fun h x p => h x (fun _ n => (n trivial).elim) (fun i _ => congrFun p i),
    fun h x _ u => h x (funext fun i => u i trivial)⟩

theorem restricted (k : Alt K) (f : J → I) : Alt (K.submatrix f f) := by
  intro x
  rw [← embed_pair]
  exact k _

theorem same_zero (h : Graded K χ Bool.not) {i j : I} (e : χ i = χ j) : K i j = 0 := by
  by_contra ne
  have p := h _ _ ne
  rw [← e] at p
  cases u : χ i <;> simp [u] at p

theorem arrange (c : Graded K χ Bool.not) (reg : Regular K) :
    ∃ f : {i // χ i = true} ⊕ {i // χ i = true} ≃ I,
    (∀ i, χ (f (.inl i)) = true) ∧ (∀ i, χ (f (.inr i)) = false) := by
  let P := fun i => χ i = true
  let e := Equiv.sumCompl P
  have left (i : {i // P i}) : χ (e (.inl i)) = true := i.property
  have right (i : {i // ¬P i}) : χ (e (.inr i)) = false := Bool.eq_false_iff.mpr i.property
  have s := (balanced ((perm e).mpr reg)
    (fun i j => same_zero (c.sub e) ((left i).trans (left j).symm))
    (fun i j => same_zero (c.sub e) ((right i).trans (right j).symm))).1
  let g := Fintype.equivOfCardEq s
  exact ⟨(Equiv.sumCongr (Equiv.refl _) g).trans e,left,fun i => right (g i)⟩

structure Pieces (A : Matrix I I F) (s : (E × Bool) ⊕ U ≃ I)
    (Z : Type) [DecidableEq Z] (a : I → Z) : Prop where
  paired : ∀ e, a (s (.inl (e,false))) = a (s (.inl (e,true)))
  count : ∀ z, (Blocks.fiber (fun u => a (s (.inr u))) z).card = 0 ∨
      (Blocks.fiber (fun u => a (s (.inr u))) z).card = 2
  test : ∀ z, Schur.Nonsingular A (Blocks.fiber a z)

theorem split_blocks (k : Alt K) (c : Graded K χ Bool.not) (reg : Regular K)
    (s : (E × Bool) ⊕ U ≃ I) :
    let Z := Blocks.Label (Blocks.Ax {i // χ i = true})
    ∃ a : I → Z, Pieces K s Z a := by
  classical
  obtain ⟨f,l,r⟩ := arrange c reg
  let M := K.submatrix f f
  have reg' : Regular M := (perm f).mpr reg
  have p (i j) : M (.inl i) (.inl j) = 0 :=
    same_zero (c.sub f) ((l i).trans (l j).symm)
  have q (i j) : M (.inr i) (.inr j) = 0 :=
    same_zero (c.sub f) ((r i).trans (r j).symm)
  have h : Regular (M.submatrix Sum.inl Sum.inr) := (balanced reg' p q).2.1
  obtain ⟨a,d,u,_,w⟩ := Blocks.refine_matrix _ (s.trans f.symm)
    ((Matrix.isUnit_iff_isUnit_det _).mp (regular_iff.mp h)).ne_zero
  refine ⟨a ∘ f.symm,u,w,?_⟩
  have good := masked (restricted k f) p q d
  apply regular_fiber
  rw [← perm f]
  have eq : (silent K (a ∘ f.symm)).submatrix f f = silent M a := by
    ext i j
    simp [silent,M]
  exact eq.symm ▸ good

end NR15.Root.Binary
