import NR15.Tier.Contact

/-! Inserting one heavy pair into a side choice. The coefficient
on the heavy arm depends only on the side choice and the heavy stem. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree.Heavy
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Module
variable {F I C H : Type} [Field F] [DecidableEq I]
  {o : C → H} {stem : H → I} {v : C → I → F}

def update (A : Form F (I → F)) (d : Dual F (I → F))
    (h : I) (x : Channel F I) :=
  (test A d).comp ((LinearMap.mulRight F x).comp (spoke F h))

def slope (A : Form F (I → F)) (d : Dual F (I → F))
    (h : I) (x : Channel F I) := vac (cut d (A.C (basisElt F h * x)))

variable (A : Form F (I → F)) (d : Dual F (I → F)) (h : I)
  (x : Channel F I) (z : I → F)
theorem slope_eq :
    slope A d h x = d (axis F h) * vac (A.C x) - A.val (axis F h) (test A d x) := by
  change vac (cut d (A.C (gen F (axis F h) * x))) =
    _ - A.val _ (firstVec (cut d (A.C x)))
  rw [A.expand,map_add,map_add,cut_gen,map_sub,map_mul,vac_gen,zero_mul,sub_zero,
    map_smul,smul_eq_mul,cut_swap,map_neg,eval_first,sub_eq_add_neg]

theorem isolate (fd : d z = 0) (fh : A.val z (axis F h) = 0)
    (fx : cut (A.val z) x = 0) :
    update A d h x z = slope A d h x • z := by
  change response d (A.C (gen F (axis F h) * gen F z * x)) = _
  rw [gen_swap,neg_mul,mul_assoc,map_neg,map_neg,A.expand,← A.C_cut,
    cut_gen,fh,fx,zero_smul,mul_zero,sub_zero,map_zero,add_zero,response_gen,fd,
    zero_smul,zero_sub,neg_neg]
  rfl

theorem project (f : Dual F (I → F)) (fh : f (axis F h) = 0)
    (fx : cut f x = 0) :
    f (update A d h x z) = slope A d h x * f z := by
  change f (firstVec (cut d (A.C (gen F (axis F h) * gen F z * x)))) = _
  rw [eval_first,cut_swap,← A.C_cut,mul_assoc,cut_gen,fh,zero_smul,zero_sub,
    cut_gen,fx,mul_zero,sub_zero,mul_smul_comm,map_neg,map_neg,map_neg,
    map_neg,neg_neg,map_smul,map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

omit [DecidableEq I] in
theorem project_zero (f : Dual F (I → F)) (fx : cut f x = 0) :
    f (test A d x) = 0 := by
  change f (firstVec (cut d (A.C x))) = 0
  rw [eval_first,cut_swap,← A.C_cut,fx,map_zero,map_zero,neg_zero,map_zero]

theorem kills {f : Dual F (I → F)} (g : ∀ i, f (axis F (stem (o i))) = 0)
    (q : ∀ i, f (v i) = 0) (j : Choice o) :
    cut f (product (letter o stem v) j) = 0 := by
  unfold product
  induction j.val.toList with
  | nil => exact cut_one f
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    change cut f (gen F (axis F (stem (o i))) * gen F (v i) * _) = _
    rw [mul_assoc,cut_gen,g,cut_gen,q,ih,zero_smul,zero_smul,mul_zero,sub_zero,
      mul_zero,sub_zero]

end NR15.Tier.Tree.Heavy
