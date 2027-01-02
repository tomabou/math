import NR15.Tier.Prepare

/-! Restricting the residual to a child interval preserves the
padded-kernel problem by a common, explicitly materialized lift. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream.Board
open NR53 NR53.Skew Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] (x : Board F)
  {l k i : ℕ}

def subTable (w : Index) (X : Grid F) :=
  rectangle w.1 w.1 (fun i j => X (w.2.1 i) (w.2.1 j))

def subMask (l k : ℕ) (w : Index) (v : Grid Bool) (p : Mem Bool) :=
  tab (fun _ => false) k (fun i => tab false w.1
    (fun j => v (l+i) (w.2.1 j) && !p (w.2.1 j)))

def subUsage (l k : ℕ) (u : Mem Bool) := tab false k (fun i => u (l+i))

abbrev slice (l k : ℕ) : Board F :=
  ⟨x.width,k,subTable x.next x.shrunk,subUsage l k x.used,
    subMask l k x.next x.label x.selection⟩

theorem slice_label (l : ℕ) (hi : i < k) (j : Fin x.width) :
    (x.slice l k).label i j.val =
      (x.label (l+i) (x.old j).val && !x.selection (x.old j).val) := by
  change subMask _ _ _ _ _ _ _ = _
  simp only [subMask,tab_in _ _ hi,tab_in _ _ (show j.val < x.next.1 from j.isLt)]
  rfl

theorem slice_asks (a : l+k ≤ x.t) (h : (x.slice l k).Asks i) : x.Asks (l+i) := by
  have q : i < k := h.1
  exact ⟨by omega,by simpa only [slice,subUsage,tab_in _ _ q] using h.2⟩

theorem include_asks (hi : i < k) (h : x.Asks (l+i)) : (x.slice l k).Asks i :=
  ⟨hi,by simpa only [slice,subUsage,tab_in _ _ hi] using h.2⟩

theorem slice_set (a : l+k ≤ x.t) (h : (x.slice l k).Asks i) :
    x.old '' ((x.slice l k).set i : Set (Fin x.width)) =
      ((x.set (l+i) \ x.picked : Finset (Fin x.n)) : Set (Fin x.n)) := by
  have member (j : Fin x.width) :
      j ∈ (x.slice l k).set i ↔ x.old j ∈ x.set (l+i) \ x.picked := by
    rw [set,mem_ids,x.slice_label l (show i < k from h.1)]
    simp [set,picked]
  apply Set.Subset.antisymm
  · rintro _ ⟨j,m,rfl⟩
    exact (member j).mp m
  · intro j m
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    obtain ⟨v,rfl⟩ := x.inside j (mem_sdiff.mpr ⟨x.set_subset (x.slice_asks a h) u,t⟩)
    exact ⟨v,(member v).mpr m,rfl⟩

theorem mixed_slice (l : ℕ) {b d : ℕ} (a : b+d ≤ k) :
    ((x.slice l k).mixed b d).card ≤ (x.mixed (l+b) d).card := by
  have aux {j : ℕ} (hj : (x.slice l k).Active b d j) :
      j < k ∧ x.Active (l+b) d (l+j) := by
    obtain ⟨s,t,u⟩ := hj
    have m := t.trans_le a
    exact ⟨m,by omega,by omega,by simpa only [slice,subUsage,tab_in _ _ m] using u⟩
  rw [← card_image_of_injective _ x.inject]
  apply card_le_card
  intro r hr
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
  obtain ⟨u,v,hu,hv,ne⟩ := ((x.slice l k).mixed_iff _ _ _).mp hs
  obtain ⟨e,q⟩ := aux hu
  obtain ⟨g,w⟩ := aux hv
  refine (x.mixed_iff _ _ _).mpr ⟨_,_,q,w,?_⟩
  intro eq
  exact ne (by rw [slice_label _ _ e,slice_label _ _ g,eq])

variable {x}

theorem Valid.submatrix (h : x.Valid) (l k : ℕ) :
    (x.slice l k).A = (residual x.A x.picked).submatrix x.old x.old := by
  rw [← h.shrink]
  ext i j
  exact rectangle_in (fun i j => x.shrunk (x.next.2.1 i) (x.next.2.1 j)) (show i.val < x.next.1 from i.isLt) (show j.val < x.next.1 from j.isLt)

theorem Valid.rel (h : x.Valid) (a : l+k ≤ x.t) (t : (x.slice l k).Asks i) :
    OnKernel (padded (x.slice l k).A ((x.slice l k).set i))
      (padded x.A (x.set (l+i)))
      ((Stream.lift x.A x.picked).mulVecLin.comp (gather F x.old))
      ((lookup F x.old).comp (remove F x.picked)) := by
  rw [h.submatrix]
  have e := padded_submatrix (residual x.A x.picked) x.inject
    ((x.slice l k).set i : Set (Fin x.width))
  rw [x.slice_set a t] at e
  exact e.trans (h.piv.kernel (x.core_subset (x.slice_asks a t))).symm

theorem Valid.half (h : x.Valid) (a : l+k ≤ x.t) (two : x.t = k+k) :
    (x.slice l k).Valid := by
  constructor
  · exact h.nonempty
  · change x.width ≤ 8*k+2
    have := h.bound
    omega
  · rw [h.submatrix]
    exact h.piv.residual_alt.pull _
  · intro j t
    obtain ⟨v,hv⟩ := h.query _ (x.slice_asks a t)
    exact ⟨_,(h.rel a t).symm.line hv⟩
  · intro b d q
    have e : b + d ≤ k := q
    exact (x.mixed_slice _ e).trans (h.variation _ _ (by omega))

end NR15.Tier.Stream.Board
