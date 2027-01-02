import NR15.Tier.SxPair
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}


theorem Twin.detect (t : Twin R i j)
    (w : a * D.c i + b * D.c j = 0)
    (m : ∀ y ∈ R.W univ D.c, a * (D.B *ᵥ y) i + b * (D.B *ᵥ y) j = 0)
    (u : x ∈ R.W univ D.c) : a * x j - b * x i = 0 := by
  let K := FractionRing (Polynomial F)
  haveI : Infinite K := Infinite.of_injective _ (IsFractionRing.injective (Polynomial F) K)
  let f := algebraMap F K
  let z := a • D.B i + b • D.B j
  have q : R.Blocks univ D.c z := by
    rw [R.blocks_iff]
    intro y t
    rw [show z = a • D.B i + b • D.B j from rfl,add_dotProduct,smul_dotProduct,
      smul_dotProduct,smul_eq_mul,smul_eq_mul]
    exact m _ t
  have h : Twin (R.over K) i j := ⟨t.left,t.right,t.diff,t.only⟩
  have r : f ∘ z = (f a) • (D.over K).B i + (f b) • (D.over K).B j := by
    funext l
    change f (a * D.B i l + b * D.B j l) = f a * f (D.B i l) + f b * f (D.B j l)
    rw [map_add,map_mul,map_mul]
  have g := (R.blocks_over K _ _ _).mpr q
  rw [r] at g
  have d : f a * (D.over K).c i + f b * (D.over K).c j = 0 := by
    change f a * f (D.c i) + f b * f (D.c j) = 0
    rw [← map_mul,← map_mul,← map_add,w,map_zero]
  apply f.injective
  rw [map_zero,map_sub,map_mul,map_mul]
  have l := (R.W_over K _ _ _).mpr u
  refine h.family ?_ l
  intro y e
  have b₀ := ((R.over K).blocks_iff _ _ _).mp g y e
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at b₀
  rw [mul_add,mul_add,add_add_add_comm,d,zero_add]
  exact b₀

end NR15.Petal
