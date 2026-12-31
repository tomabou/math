import Rank2.Large.Divided

/-! A change on one local chart is implemented by overwriting just
the corresponding square in the large table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Finset Module
variable {m : ℕ} {K : Type} [Field K] {p : Zones (Fin m)}
  {G : Finset (Fin m)} {V : Submodule K (Line m → K)}
  {P : Matrix (Line m) (Line m) K} {J : Finset (Line m)}
  {Q : Matrix (Line G.card) (Line G.card) K}
  {D : Finset (Line G.card)} {U : Submodule K (Line G.card → K)}

def patch (G : Finset (Fin m)) (P : Matrix (Line m) (Line m) K)
    (Q : Matrix (Line G.card) (Line G.card) K) :=
  P - P * proj K G + extendM G Q

def patchSet (G : Finset (Fin m)) (J : Finset (Line m)) (D : Finset (Line G.card)) :=
  (J \ coords G) ∪ D.image (label G)

theorem patchSet_size (G : Finset (Fin m)) (J : Finset (Line m)) (D : Finset (Line G.card)) :
    (patchSet G J D).card = (J \ coords G).card + D.card := by
  have hd : Disjoint (J \ coords G) (D.image (label G)) := by
    refine disjoint_left.mpr ?_
    intro j hj hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact (mem_sdiff.mp hj).2 ((in_coords ..).mpr (label_mem G i))
  rw [patchSet,card_union_of_disjoint hd,card_image_of_injective _ (label_inj G)]

theorem patchSet_self (G : Finset (Fin m)) (J : Finset (Line m)) :
    patchSet G J (inside G J) = J := by
  ext i
  constructor
  · intro hi
    rcases mem_union.mp hi with h|h
    · exact (mem_sdiff.mp h).1
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact (in_inside ..).mp hk
  · intro hi
    by_cases h : i.1 ∈ G
    · obtain ⟨k,rfl⟩ := label_onto h
      exact mem_union_right _ (mem_image.mpr ⟨k,(in_inside ..).mpr hi,rfl⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,mt (in_coords G i).mp h⟩)

theorem Seen.portion (h : Seen J V) (hv : Divided p V) (hg : Closed p G) :
    Seen (inside G J) (Large.portion G V) := by
  intro x hx hz
  have hs : (axis K G)ᵀ *ᵥ x ∈ V := portion_lift hv hg ⟨x,hx,rfl⟩
  have ht : (axis K G)ᵀ *ᵥ x = 0 := by
    refine h _ hs ?_
    intro i hi
    by_cases he : i.1 ∈ G
    · obtain ⟨j,rfl⟩ := label_onto he
      rw [lifted_at]; exact hz j ((in_inside ..).mpr hi)
    · exact lifted_off _ _ he
  ext i
  rw [← lifted_at G x i,ht]; rfl

theorem patch_vec (G : Finset (Fin m)) (P : Matrix (Line m) (Line m) K)
    (Q : Matrix (Line G.card) (Line G.card) K) (x : Line m → K) :
    patch G P Q *ᵥ x = P *ᵥ (x - proj K G *ᵥ x) + (axis K G)ᵀ *ᵥ Q *ᵥ axis K G *ᵥ x := by
  rw [patch,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.mulVec_sub,extendM,
    Matrix.mulVec_mulVec x,Matrix.mulVec_mulVec x,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem Chart.patch (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G)
    (hq : Chart Q D (Large.portion G V ⊔ U)) :
    Chart (Large.patch G P Q) (patchSet G J D) (V ⊔ U.map (axis K G)ᵀ.mulVecLin) := by
  constructor
  · intro x hx
    obtain ⟨v,hv',_,⟨u,hu,rfl⟩,rfl⟩ := mem_sup.mp hx
    have hv0 : axis K G *ᵥ v ∈ Large.portion G V ⊔ U :=
      mem_sup_left ⟨v,hv',rfl⟩
    rw [Matrix.mulVec_add,patch_vec,hp.kills _ (Submodule.sub_mem _ hv' (hv _ hg _ hv')),
      hq.kills _ hv0,Matrix.mulVec_zero,zero_add,zero_add,patch_vec,mulVecLin_apply,
      ← axis_long,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec u (axis K G),
      axis_short,Matrix.one_mulVec,sub_self,Matrix.mulVec_zero,zero_add,
      hq.kills _ (mem_sup_right hu),Matrix.mulVec_zero]
  · intro x i hi
    rw [patch_vec,Pi.add_apply]
    rcases mem_union.mp hi with h|h
    · obtain ⟨hj,hh⟩ := mem_sdiff.mp h
      rw [hp.clear _ _ hj,lifted_off _ _ (mt (in_coords ..).mpr hh),zero_add]
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      rw [lifted_at,hq.clear _ _ hj,add_zero,Matrix.mulVec_sub,hp.commutes hv hg,
        Pi.sub_apply,proj_vec,ite_eq_left (label_mem G _),sub_self]
  · intro x
    have hu : (Large.portion G V ⊔ U).map (axis K G)ᵀ.mulVecLin ≤
        V ⊔ U.map (axis K G)ᵀ.mulVecLin := by
      rw [Submodule.map_sup]
      exact sup_le_sup_right (portion_lift hv hg) _
    have hk := hu (show (axis K G)ᵀ *ᵥ (axis K G *ᵥ x - Q *ᵥ axis K G *ᵥ x) ∈ _ from
      ⟨_,hq.carry (axis K G *ᵥ x),rfl⟩)
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec x (axis K G)ᵀ,axis_long] at hk
    have hh := Submodule.add_mem _ (mem_sup_left 
      (hp.carry (x - proj K G *ᵥ x))) hk
    rw [patch_vec]
    convert hh using 1
    abel
  · intro x hx
    have hs : ∀ j ∈ J, (x - proj K G *ᵥ x) j = 0 := by
      intro j hj
      rw [Pi.sub_apply,proj_vec]
      split
      · exact sub_self _
      · rename_i he
        exact sub_eq_zero.mpr (hx _ (mem_union_left _ (mem_sdiff.mpr
          ⟨hj,mt (in_coords ..).mp he⟩)))
    have hs' : ∀ i ∈ D, (axis K G *ᵥ x) i = 0 := by
      intro i hi
      rw [axis_vec]
      exact hx _ (mem_union_right _ (mem_image.mpr ⟨i,hi,rfl⟩))
    rw [patch_vec,hp.fixes _ hs,hq.fixes _ hs',Matrix.mulVec_mulVec x (axis K G)ᵀ,
      axis_long,sub_add_cancel]

end Rank2.Large
