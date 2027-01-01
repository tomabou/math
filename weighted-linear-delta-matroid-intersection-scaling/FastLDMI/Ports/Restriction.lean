import FastLDMI.Ports.Existence

/-!
# Restriction of the existence test to one block

Both probes vanish off the block. Only the selected arm support and
the kernel system are needed for this argument.
-/
open Matrix Finset Sum LDMI FastLDMI.Star
open scoped Matrix
namespace FastLDMI.Polar
open Bundle
namespace Port
variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {g : V → I} {i : I} {m : V → V} {B : Matrix V V K} {d J : Finset V} {f r : V → K}
  {u : Part g i → Part g i}

omit [Fintype I] in
theorem Distinct.restrict (w : Distinct m d) (p : ∀ j, (u j).val = m j.val) :
    Distinct u (cut g i d) := by
  obtain ⟨a,b⟩ := distinct_iff.mp w
  rw [distinct_iff]
  constructor
  · intro x mx y my k
    exact Subtype.ext (a (mem_cut g |>.mp mx) (mem_cut g |>.mp my)
      (by rw [← p,← p,k]))
  · intro x hx
    rw [mem_cut,p]
    exact b _ ((mem_cut g).mp hx)

omit [Fintype I] in
theorem cut_spread (d : Finset V) (c : ∀ j, g (m j) = g j)
    (p : ∀ j, (u j).val = m j.val) :
    cut g i (spread m d) = spread u (cut g i d) := by
  ext j
  rw [mem_cut,spread_mem,spread_mem,mem_cut]
  apply or_congr_left
  constructor
  · rintro ⟨x,hx,t⟩
    have e : g x = i := by rw [← c x,t,j.property]
    exact ⟨⟨x,e⟩,(mem_cut g).mpr hx,Subtype.ext ((p _).trans t)⟩
  · rintro ⟨x,hx,t⟩
    exact ⟨_,(mem_cut g).mp hx,(p _).symm.trans (congrArg Subtype.val t)⟩

theorem dot_in (x : Part g i → K) (y : V → K) :
    y ⬝ᵥ loneV g i x = atV g i y ⬝ᵥ x := by rw [dotProduct_comm,dot_lone,dotProduct_comm]

theorem KernelTest_cut (z : KernelTest B J f r)
    (l : ∀ j, g j ≠ i → f j = 0 ∧ r j = 0 ∧ ∀ k, g k = i → B j k = 0) :
    KernelTest (B.submatrix Subtype.val Subtype.val) (cut g i J) (atV g i f) (atV g i r) := by
  intro x a b t w v y
  have d : Supp J (loneV g i x) := by
    intro j n
    rw [loneV]; split
    · apply t; rwa [mem_cut]
    rfl
  have e (j : V) (hj : j ∈ J) :
      (B *ᵥ loneV g i x) j = (a • f + b • r) j := by
    change B j ⬝ᵥ loneV g i x = _
    rw [dot_in]
    by_cases c : g j = i
    · exact y ⟨j,c⟩ ((mem_cut g).mpr hj)
    obtain ⟨s,m,n⟩ := l _ c
    have h : atV g i (B j) = 0 := funext fun k => n k.val k.property
    rw [h,zero_dotProduct,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,s,m,
      smul_zero,smul_zero,add_zero]
  obtain ⟨k,ab⟩ := z _ _ _ d (by rw [dot_in,w]) (by rw [dot_in,v]) e
  exact ⟨by rw [← atV_lone g i x,k,atV_zero],ab⟩

theorem restrict (c : ∀ j, g (m j) = g j) (p : ∀ j, (u j).val = m j.val)
    (l : ∀ j, g j ≠ i → f j = 0 ∧ r j = 0 ∧ ∀ k, g k = i → B j k = 0)
    (z : Pass m B f r) :
    Pass u (B.submatrix Subtype.val Subtype.val) (atV g i f) (atV g i r) := by
  rw [pass_iff] at z ⊢
  obtain ⟨d,w,y⟩ := z
  exact ⟨_,w.restrict p,by rw [← cut_spread d c p]; exact KernelTest_cut y l⟩

end Port
end FastLDMI.Polar
