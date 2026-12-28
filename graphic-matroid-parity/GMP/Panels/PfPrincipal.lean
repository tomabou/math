import GMP.Panels.PfContact

/-!
# Alternating determinant on an arbitrary injective listing
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset Matrix
open UMP.HI.Face.Stair.Direct

variable {V I J : Type} {t : State V Bit} {base : V → Bool} {x y : V}

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem split_det [Fintype J] [DecidableEq J] (bi : Bipartite base t.A)
    {r : I → V} {c : J → V} (hr : ∀ i, base (r i) = true) (hc : ∀ j, base (c j) = false)
    (ir : Function.Injective r) (ic : Function.Injective c) :
    ((contact t).submatrix (Sum.elim r c) (Sum.elim r c)).det ≠ 0 ↔
      value t (univ.image r ∪ univ.image c) ≠ 0 := by
  rw [split_matrix bi hr hc,skew_iff]
  have eq (f : I ≃ J) :
      ((Matrix.of fun i j => t.A (r i) (c j)).submatrix id f).det =
        value t (univ.image r ∪ univ.image c) := by
    let L : Selection V I := ⟨r,c ∘ f,ir,ic.comp f.injective,fun i j z => by
      change r i = c (f j) at z
      exact Bool.noConfusion ((hr i).symm.trans (z ▸ hc (f j)))⟩
    have all : L.vertices = univ.image r ∪ univ.image c := by
      change univ.image r ∪ univ.image (c ∘ f) = _
      rw [← image_image,image_univ_of_surjective f.surjective]
    rw [← all,← Pf.det bi (L := L) (fun j => hc (f j))]
    rfl
  constructor
  · rintro ⟨f,nz⟩
    exact (eq f).symm.trans_ne nz
  · intro nz
    let f := Fintype.equivOfCardEq (cardinality bi hr hc ir ic nz)
    exact ⟨f,(eq f).trans_ne nz⟩

theorem principal (bi : Bipartite base t.A) {f : I → V} (inj : Function.Injective f) :
    ((contact t).submatrix f f).det = value t (univ.image f) := by
  let P (i : I) := base (f i) = true
  let e := Equiv.sumCompl P
  let r (i : Subtype P) := f i.val
  let c (i : {i // ¬P i}) := f i.val
  have hr : ∀ i, base (r i) = true := fun i => i.property
  have hc : ∀ j, base (c j) = false := fun j => Bool.eq_false_iff.mpr j.property
  have cover : univ.image f = univ.image r ∪ univ.image c := by
    ext x
    simp only [mem_union,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases h : P i
      · exact .inl ⟨⟨i,h⟩,rfl⟩
      · exact .inr ⟨⟨i,h⟩,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩) <;> exact ⟨_,rfl⟩
  have co : f ∘ e = Sum.elim r c := by funext u; cases u <;> rfl
  rw [← det_submatrix_equiv_self e,submatrix_submatrix,co,cover]
  have iff := split_det bi hr hc (inj.comp Subtype.val_injective) (inj.comp Subtype.val_injective)
  by_cases nz : value t (univ.image r ∪ univ.image c) = 0
  · exact (of_not_not (mt iff.mp (not_not.mpr nz))).trans nz.symm
  · exact (nonzero _ (iff.mpr nz)).trans (nonzero _ nz).symm

end GMP.Panels.Pf
