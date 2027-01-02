import NR15.Tier.Principal

/-! Padded responses under a simultaneous row/column injection. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Matrix Set
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I]

theorem padded_submatrix (A : Matrix I I F) {e : J → I} (inj : Function.Injective e)
    (s : Set J) :
    OnKernel (padded (A.submatrix e e) s) (padded A (e '' s))
      (gather F e) (lookup F e) := by
  have act (x : J → F) (j : J) :
      (A *ᵥ gather F e x) (e j) = (A.submatrix e e *ᵥ x) j :=
    dot_gather e (A (e j)) x
  have inv (y : I → F) (hy : padded A (e '' s) y) :
      gather F e (y ∘ e) = y :=
    gather_pull inj _ (fun i ni => hy.1 _ (fun h => ni (image_subset_range e s h)))
  constructor
  · intro x hx
    constructor
    · intro i hi
      by_cases mem : i ∈ range e
      · obtain ⟨j,rfl⟩ := mem
        rw [gather_tag inj]
        exact hx.1 _ (fun n => hi ⟨j,n,rfl⟩)
      · exact gather_miss mem _
    · rintro _ ⟨j,hj,rfl⟩
      rw [act]
      exact hx.2 _ hj
  · intro y hy
    constructor
    · intro j n
      apply hy.1
      rintro ⟨k,hk,eq⟩
      exact n (inj eq ▸ hk)
    · intro j hj
      change (A.submatrix e e *ᵥ (y ∘ e)) j = _
      rw [← act, inv y hy]
      exact hy.2 _ ⟨j,hj,rfl⟩
  · intro x _
    ext j
    exact gather_tag inj x j
  · exact inv

theorem gather_comp {K : Type} [Fintype K] [DecidableEq J]
    (p : J → I) (q : K → J) (z : K → F) :
    gather F p (gather F q z) = gather F (p ∘ q) z := by
  change gather F p (∑ i, z i • (Pi.single (q i) 1 : J → F)) = _
  rw [map_sum]
  simp only [map_smul, gather_single]
  rfl

theorem OnKernel.trans {M N P : Type} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [AddCommGroup P] [Module F P]
    {Z : M → Prop} {U : N → Prop} {V : P → Prop}
    {p : M →ₗ[F] N} {q : N →ₗ[F] M} {r : N →ₗ[F] P} {s : P →ₗ[F] N}
    (h : OnKernel Z U p q) (g : OnKernel U V r s) :
    OnKernel Z V (r.comp p) (q.comp s) := by
  refine ⟨fun x hx => g.forward _ (h.forward _ hx), fun z hz => h.back _ (g.back _ hz), ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.comp_apply, g.left _ (h.forward _ hx), h.left _ hx]
  · intro z hz
    simp only [LinearMap.comp_apply, h.right _ (g.back _ hz), g.right _ hz]

end NR15.Tier
