import NR15.Flag.ProbeForm
import NR15.Tier.Slope

/-! Four-point identity with side choices, interpreted in the same
vector coordinates as the ordinary one-star and weighted-tier solvers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree
variable {F I N : Type} [Field F] [Fintype N] [DecidableEq N]
  {u : I → Probe F (N → F)} {x y z w : I} {l : List I}
  {f e : Dual F (N → F)} {h : N} {a : N → F}

theorem swap_four {R : Type} [AddCommGroup R] [Module F R] (u : I → R) (x y z w : I) :
    word F u [x,y,z,w] = word F u [y,w,z,x] := by
  simp only [word,mul_one,← mul_assoc]
  rw [gen_swap (u x) (u y),mul_assoc (-(gen F (u y) * gen F (u x)))]
  simp only [neg_mul,mul_assoc]
  rw [gen_swap (u z) (u w),mul_neg,mul_neg,neg_neg,← mul_assoc (gen F (u x)),gen_swap (u x) (u w)]
  simp only [mul_neg,neg_mul,mul_assoc]
  rw [gen_swap (u x) (u z)]
  simp only [mul_neg,neg_neg]

theorem slope (m : plain u l) (A : Wedge.Form F (N → F))
    (tx : u x = (0,f)) (hy : u y = (axis F h,0)) :
    pf (table A u) (l++[x,y]) =
      Heavy.slope A f h (word F (Prod.fst ∘ u) l) := by
  rw [m.pair A,Heavy.slope_eq]
  simp only [table,matrixOf,augment,LinearMap.mk₂_apply,tx,hy,map_zero,
    LinearMap.zero_apply,zero_add,add_zero,sub_zero]
  rw [cut_swap,map_neg]
  change _ = _ - A.val _ (firstVec _)
  rw [eval_first,sub_eq_add_neg]

set_option maxHeartbeats 850000 in
theorem channel (m : plain u l) (A : Wedge.Form F (N → F))
    (tx : u x = (0,f)) (hy : u y = (axis F h,0))
    (tz : u z = (0,e)) (aw : u w = (a,0)) :
    pf (table A u) (l++[x,y,z,w]) =
      e (Heavy.update A f h (word F (Prod.fst ∘ u) l) a) := by
  have r : pf (table A u) (l++[x,y,z,w]) = pf (table A u) (l++[y,w,z,x]) := by
    rw [table,value,value,word_append,word_append,swap_four _ x y z w]
  have t : plain u (l++[y,w]) := by
    intro i h
    rcases List.mem_append.mp h with p|p
    · exact m i p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl <;> simp [hy,aw]
  rw [r,show l ++ [y,w,z,x] = (l++[y,w]) ++ [z,x] by simp,t.pair A]
  simp only [table,matrixOf,augment,LinearMap.mk₂_apply,tx,tz,map_zero,
    zero_add,add_zero,sub_self,zero_mul]
  rw [word_append,word,word,word,mul_one,Function.comp_apply,Function.comp_apply,hy,aw,pair_shift]
  change _ = e (firstVec (cut f (A.C (gen F (axis F h) * gen F a * word F (Prod.fst ∘ u) l))))
  rw [eval_first]

end NR15.Flag.Pf
