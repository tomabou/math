import FastLDMI.Star.Generic

/-!
# Solving the block diagonal equations first

A subspace invariant under one simultaneous block substitution
contains the unique solution. This uses finite dimensionality, with no
limit argument and no restriction on the field.
-/

open Matrix LDMI
open scoped Matrix
namespace FastLDMI.Star.System
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S T : System V F} {v x : V → F}

theorem resolve_iff (S : System V F) :
    x = S.Q *ᵥ v ↔ x = S.L *ᵥ (v + S.B *ᵥ x) := by
  rw [Q,← mulVec_mulVec,mulVec_add]
  refine ⟨fun e => ?_,S.unique⟩
  rw [e]
  exact (S.M_vec _).trans (by rw [S.P_vec])

theorem subdivide (equal : T.L = S.L) :
    x = T.Q *ᵥ (v + (S.B - T.B) *ᵥ x) ↔ x = S.Q *ᵥ v := by
  rw [T.resolve_iff,S.resolve_iff,equal,sub_mulVec,add_assoc,sub_add_cancel]

theorem stable (equal : T.L = S.L) (U : Submodule F (V → F))
    (step : ∀ v ∈ U, T.Q *ᵥ (S.c + (S.B - T.B) *ᵥ v) ∈ U) :
    S.w ∈ U := by
  have base : T.Q *ᵥ S.c ∈ U := by simpa using step 0 U.zero_mem
  let R := S.B - T.B
  have closed (x) (h : x ∈ U) : T.Q *ᵥ R *ᵥ x ∈ U := by
    have g := step x h
    rw [mulVec_add] at g
    exact (U.add_mem_iff_right base).mp g
  let f : U →ₗ[F] U :=
    { toFun := fun x => ⟨x.1 - T.Q *ᵥ R *ᵥ x.1,U.sub_mem x.2 (closed x.1 x.2)⟩
      map_add' := fun x y => Subtype.ext (by simp only [Submodule.coe_add,mulVec_add]; abel)
      map_smul' := fun t x => Subtype.ext
        (by simp only [Submodule.coe_smul,RingHom.id_apply,mulVec_smul,smul_sub]) }
  have inj : Function.Injective f := by
    intro x y e
    have h : x.1 - T.Q *ᵥ R *ᵥ x.1 = y.1 - T.Q *ᵥ R *ᵥ y.1 := congrArg Subtype.val e
    have d : x.1 - y.1 = T.Q *ᵥ (0 + (S.B - T.B) *ᵥ (x.1 - y.1)) := by
      rw [zero_add,mulVec_sub,mulVec_sub]
      change x.1 - y.1 = (T.Q *ᵥ R *ᵥ x.1) - T.Q *ᵥ R *ᵥ y.1
      rw [sub_eq_iff_eq_add] at h
      nth_rw 1 [h]
      abel
    rw [subdivide equal,mulVec_zero] at d
    exact Subtype.ext (sub_eq_zero.mp d)
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj (⟨_,base⟩ : U)
  have h : x.1 - T.Q *ᵥ R *ᵥ x.1 = T.Q *ᵥ S.c := congrArg Subtype.val hx
  have s : x.1 = S.w := by
    rw [w,← subdivide equal,mulVec_add]
    exact sub_eq_iff_eq_add.mp h
  rw [← s]
  exact x.2

end FastLDMI.Star.System
