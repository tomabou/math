import FastLDMI.Star.Blocks

/-!
# Independence of the blocks

We show that the global transformations and the blockwise transformations
give the same reachable space. This permits local reasoning at each star
without a rank assumption on the original matrix.
-/
open LDMI Matrix Finset
open scoped Matrix Classical
namespace FastLDMI.Star.System

noncomputable section
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S : System V F} {i j k : V} {u v : V → F}

structure Blocks (S : System V F) where
  N : Square V F
  left : N * S.H = 1
  right : S.H * N = 1

theorem Z.sum {ι : Type} {s : Finset ι} {f : ι → V → F} (h : ∀ j ∈ s, S.Z (f j)) :
    S.Z (∑ j ∈ s, f j) := by
  intro w hw
  rw [dotProduct_sum]
  exact sum_eq_zero fun j hj => h j hj w hw

theorem Z.cold_direction (z : S.Z v) (d : Parameters S) (c : ¬S.Hot i) :
    S.Z (J F S.hub i *ᵥ S.P *ᵥ v) := by
  have zero : S.y (S.hub i) = 0 := not_ne_iff.mp c
  by_cases e : S.y i = 0
  · rw [J_vec,z.passive d zero,z.passive d e,zero_smul,zero_smul,sub_zero]
    exact Z.zero _
  have h : J F S.hub i *ᵥ S.P *ᵥ v = ((S.P *ᵥ v) i / S.y i) • S.r i := by
    rw [J_vec,z.passive d zero,r,J_vec,zero,smul_sub,zero_smul,smul_zero,smul_smul,
      div_mul_cancel₀ _ e]
  rw [h]; exact (Z.first _ _).smul _

theorem Z.cold_image (z : S.Z v) (d : Parameters S) (c : ¬S.Hot i) :
    S.Z (S.pr i (S.M *ᵥ v)) := by
  rw [M_vec,pr_add,L,pencil_vec,pr_sum]
  refine (z.proj d i).add (Z.sum ?_)
  intro j _
  rw [pr_smul,pr_J]
  apply Z.smul
  split
  · rename_i h
    exact z.cold_direction d (mt (h.hot d).mpr c)
  · exact Z.zero _

namespace Blocks
variable (b : Blocks S)

theorem HN (v : V → F) : S.H *ᵥ b.N *ᵥ v = v := by
  rw [mulVec_mulVec,b.right,one_mulVec]

theorem NH (v : V → F) : b.N *ᵥ S.H *ᵥ v = v := by
  rw [mulVec_mulVec,b.left,one_mulVec]

theorem N_pr (i : V) (v : V → F) : b.N *ᵥ S.pr i v = S.pr i (b.N *ᵥ v) := by
  conv_lhs => rw [← b.HN v,← H_pr,b.NH]

theorem N_zero (cold : ¬S.Hot i) (v : V → F) : (b.N *ᵥ v) i = v i := by
  rw [← H_cold cold (b.N *ᵥ v),b.HN]

theorem local_w (d : Parameters S) (h : S.Hot i) :
    S.Z (b.N *ᵥ S.pr i S.w) := by
  let x := b.N *ᵥ S.pr i S.w
  have hx : S.pr i x = x := by unfold x; rw [← N_pr,pr_pr]
  have e := S.pr_H d h x
  rw [hx,M_vec,pr_add,hx,← L_pr] at e
  have y : S.H *ᵥ x = S.pr i S.w := b.HN _
  rw [y,pr_pr,w_vec,← L_pr] at e
  let a := S.pr i S.y - S.pr i (S.P *ᵥ x)
  have g : S.L *ᵥ a = x := by
    unfold a
    rw [mulVec_sub,e,add_sub_cancel_right]
  apply Z.hot_of d h hx
  have q := alternating S.altL a
  rw [g,show a = S.pr i S.y - S.pr i (S.P *ᵥ x) from rfl,sub_dotProduct,pr_dot,pr_dot,
    hx,dotProduct_comm (S.P *ᵥ x),alternating S.altP,sub_zero] at q
  exact q


theorem local_M (d : Parameters S) (v : V → F) (z : S.Z v) (i : V) :
    S.Z (S.pr i (b.N *ᵥ S.M *ᵥ v)) := by
  by_cases h : S.Hot i
  · let out := v - S.pr i v
    have ho : S.pr i out = 0 := by simp [out,pr_sub]
    have hz : S.Z out := z.sub (z.proj d i)
    obtain ⟨t,ht⟩ := hz.across d h ho
    have e : S.pr i (S.M *ᵥ out) = t • S.pr i S.w := by
      rw [M_vec,pr_add,ho,zero_add,← L_pr,ht,mulVec_smul,L_pr,w_vec]
    unfold out at e
    rw [mulVec_sub,pr_sub,← pr_H d h,← H_pr,sub_eq_iff_eq_add] at e
    rw [← b.N_pr,e,mulVec_add,mulVec_smul,b.NH]
    exact ((b.local_w d h).smul _).add (z.proj d i)
  · have g : S.pr i (b.N *ᵥ S.M *ᵥ v) = S.pr i (S.M *ᵥ v) := by
      refine pr_congr fun j e => b.N_zero (mt (e.hot d).mpr h) _
    rw [g]; exact z.cold_image d h

theorem to_local (d : Parameters S) (z : S.Z v) : S.Z (b.N *ᵥ S.M *ᵥ v) :=
  Z.of_proj (b.local_M d v z)

include b in
theorem to_global (d : Parameters S) (z : S.Z v) :
    ∃ u, S.Z u ∧ S.M *ᵥ u = S.H *ᵥ v := by
  let p : Submodule F (V → F) :=
    ⟨⟨⟨S.Z,fun x y => Z.add x y⟩,Z.zero S⟩,fun t _ hx => Z.smul hx t⟩
  let f : p →ₗ[F] p :=
    { toFun := fun x => ⟨b.N *ᵥ S.M *ᵥ x.1,b.to_local d x.2⟩
      map_add' := fun x y => Subtype.ext (by simp only [Submodule.coe_add,mulVec_add])
      map_smul' := fun t x => Subtype.ext (by simp only [Submodule.coe_smul,
        RingHom.id_apply,mulVec_smul]) }
  have inject : Function.Injective f := by
    intro x y e
    have k : b.N *ᵥ S.M *ᵥ x.1 = b.N *ᵥ S.M *ᵥ y.1 := congrArg Subtype.val e
    have j := congrArg (S.H *ᵥ ·) k
    dsimp only at j
    rw [b.HN,b.HN] at j
    have r := congrArg ((1 - S.L * S.B) *ᵥ ·) j
    simp only [mulVec_mulVec,L,S.left,one_mulVec] at r
    exact Subtype.ext r
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inject (⟨v,z⟩ : p)
  have e : b.N *ᵥ S.M *ᵥ u.1 = v := congrArg Subtype.val hu
  refine ⟨u,u.2,?_⟩
  rw [← e,b.HN]

end Blocks
end
end FastLDMI.Star.System
