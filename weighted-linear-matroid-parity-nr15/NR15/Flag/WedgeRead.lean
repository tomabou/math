import NR15.Flag.Bridge
import NR53.TwoPart

/-! The Pfaffian witness table in the flag bound is the vacuum
coefficient of the physical equality contact, in arbitrary characteristic.
The formula includes appended pairs of tests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf
open NR53 NR53.Wedge Module
variable {F I V : Type} [Field F] [AddCommGroup V] [Module F V]

def readWith (d : Ext F V →ₗ[F] F) (u : I → V) : Form I F :=
  fun l => d (word F u l)

theorem read_cut (d : Ext F V →ₗ[F] F) (u : I → V) (e : Dual F V) (l : List I) :
    c (e ∘ u) (readWith d u) l = d (cut e (word F u l)) := by
  induction l generalizing d with
  | nil => simp [c,word]
  | cons i l ih =>
    let D := d.comp (LinearMap.mulLeft F (gen F (u i)))
    have t : front i (readWith d u) = readWith D u := by
      funext s
      rw [front,readWith,word]
      rfl
    rw [c,t,ih D,word,cut_gen,map_sub,map_smul,smul_eq_mul]
    rfl

def matrixOf (A : Wedge.Form F V) (u : I → V) : I → I → F :=
  fun i j => A.val (u i) (u j)

theorem physical (A : Wedge.Form F V) (u : I → V) :
    Represents (matrixOf A u) (readWith (vac.toLinearMap.comp A.C) u) := by
  constructor
  · simp [readWith,word]
  intro i
  funext l
  change vac (A.C (word F u (i::l))) = c ((A.val (u i)) ∘ u) _ _
  rw [read_cut,word,A.expand,map_add,map_mul,vac_gen,zero_mul,zero_add]
  exact (congrArg vac (A.C_cut _ _)).symm

theorem value (A : Wedge.Form F V) (u : I → V) (l : List I) :
    pf (matrixOf A u) l = vac (A.C (word F u l)) :=
  congrFun (physical A u).unique.symm l

theorem pair_shift (v w : V) (u : I → V) (l : List I) :
    word F u l * (gen F v * gen F w) = gen F v * gen F w * word F u l := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    rw [word,mul_assoc,ih,← mul_assoc,← mul_assoc,gen_swap (u i) v,neg_mul,mul_assoc,
      gen_swap (u i) w,mul_neg,neg_neg,← mul_assoc,← mul_assoc]

theorem two (A : Wedge.Form F V) (u : I → V) (l : List I) (x y : I) :
    pf (matrixOf A u) (l++[x,y]) =
      A.val (u x) (u y)*vac (A.C (word F u l)) +
        vac (cut (A.val (u x)) (cut (A.val (u y)) (A.C (word F u l)))) := by
  rw [value,word_append,word,word,word,mul_one,pair_shift,mul_assoc,
    A.expand,map_add,map_mul,vac_gen,zero_mul,zero_add,A.expand,map_add,cut_gen,
    map_add,map_sub,map_mul,vac_gen,zero_mul,sub_zero,map_smul,smul_eq_mul]

end NR15.Flag.Pf
