import NR53.Persistence

/-! Simultaneous substitution for groups opened at an endpoint.
Each ideal local factor need only be a linear combination of leading
terms of legal local choices. All substitutions preserve every active
readout with the same coefficients. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ} {x y : Ext F (I → F)}
  {w b : ℤ} {j : I} {L : Set I}

def leadingSet (p : I → ℤ) (A : Set (Ext F (I → F))) :=
  {y | ∃ x ∈ A, Exposure p 0 0 0 x y}

def Restores (R : Hubs D H) (p : I → ℤ) (A : H → Set (Ext F (I → F))) :=
  ∀ h, virtuals R h ⊆ Submodule.span F (leadingSet p (A h))

variable {A : H → Set (Ext F (I → F))} {T : Set H}
  {z : I → F}

omit [Fintype I] in
theorem Mix.lift_leading (a : Mix (fun h => leadingSet p (A h)) T y) :
    ∃ x, Mix A T x ∧ Exposure p 0 0 0 x y := by
  induction a with
  | empty => exact ⟨1,.empty _,.nil⟩
  | take v q _ ih =>
    obtain ⟨x,h,e⟩ := q
    obtain ⟨t,b,u⟩ := ih
    exact ⟨_,.take v h b,(e.product u).change (zero_add _) (zero_add _)⟩

theorem Balanced.same_read {a : ℤ} (b : Balanced R p a)
    (u : ∀ i, z i ≠ 0 → p i = a) (e : Exposure p 0 0 0 x y) :
    z ⬝ᵥ readout (leadHubs R p a) (leading D p a).c y = z ⬝ᵥ readout R D.c x := by
  have f : TestRow p 0 (-a) 0 z := fun i v => ⟨by simp [u _ v],rfl⟩
  change tested (matrixForm (leading D p a).form) _ _ y = tested (matrixForm D.form) _ _ x
  rw [tested_eq,tested_eq,(((e.contract b.contacts).cut_pair b.priced).cut_pair
    f.priced).scalar.2]
  simp

theorem Restores.lift [Fintype U] {a : ℤ} (r : Restores R p A) (b : Balanced R p a)
    (u : ∀ i, z i ≠ 0 → p i = a)
    (h : ∀ y ∈ Submodule.map (readout R D.c) (blends F A Set.univ), z ⬝ᵥ y = 0) :
    (leadHubs R p a).Blocks univ (leading D p a).c z := by
  rw [blocks_iff,← virtual_span _ _ Set.univ univ (fun _ => by simp)]
  rintro _ ⟨y,v,rfl⟩
  have m : blends F (virtuals (leadHubs R p a)) Set.univ ≤
      blends F (fun k => leadingSet p (A k)) Set.univ := replace_parts (fun k _ => r k)
  let J := leadHubs R p a
  let l := (dotProductEquiv F I z).comp (readout J (leading D p a).c)
  have d : blends F (fun k => leadingSet p (A k)) Set.univ ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    intro w q
    obtain ⟨x,t,e⟩ := Mix.lift_leading q
    exact LinearMap.mem_ker.mpr ((b.same_read u e).trans (h _ ⟨_,t.member,rfl⟩))
  exact LinearMap.mem_ker.mp (d (m v))

end NR53.Wedge
