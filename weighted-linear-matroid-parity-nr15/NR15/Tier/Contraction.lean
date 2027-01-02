import NR15.Tier.Cofactors

/-!
Contraction of one pair at a time in a blade. Applying the top form
gives the column-kernel relation, with signs valid over every field.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset
variable {F R I V : Type} [Field F] [DecidableEq I]
  [AddCommGroup V] [Module F V] (A : I × Bool → V) (d : Dual F V)

def termAt (s : Finset I) (i : I) :=
  d (A (i,false)) • (gen F (A (i,true)) * blade F A (s.erase i)) -
  d (A (i,true)) • (gen F (A (i,false)) * blade F A (s.erase i))

theorem cut_blade (s : Finset I) :
    cut d (blade F A s) = ∑ i ∈ s, termAt A d s i := by
  induction s using Finset.induction_on with
  | empty => simp [blade_empty]
  | @insert i s n h =>
    have advance (j : I) (e : j ∈ s) :
        termAt A d (insert i s) j = pair A i * termAt A d s j := by
      have g : j ≠ i := fun q => n (q ▸ e)
      have m : i ∉ s.erase j := fun q => n (mem_of_mem_erase q)
      rw [termAt,termAt,erase_insert_of_ne g.symm,blade_insert A m,mul_sub,
        mul_smul_comm,mul_smul_comm,← mul_assoc (pair A i),← mul_assoc (pair A i),commute_gen,commute_gen,
        mul_assoc,mul_assoc]
    rw [blade_insert A n,sum_insert n,sum_congr rfl advance,← Finset.mul_sum,← h,
      termAt,erase_insert n,pair,mul_assoc,cut_gen,cut_gen,mul_sub,mul_smul_comm,
      mul_assoc]
    abel

variable [Fintype R] (B : I × Bool → R → F)

theorem column_kill (s : Finset I) (d : Dual F (R → F)) :
    ∑ i ∈ s, (d (B (i,false)) * column B s (i,false) +
      d (B (i,true)) * column B s (i,true)) = 0 := by
  classical
  by_cases c : 2 * s.card = Fintype.card R + 1
  · have z : blade F B s = 0 := by
      by_contra u
      have h := (blade_size _ _ u).2
      omega
    have t := congrArg (top F R) (cut_blade B d s)
    rw [z,map_zero,map_zero,map_sum] at t
    refine Eq.trans (sum_congr rfl ?_) t.symm
    intro i hi
    have e := card_erase_add_one hi
    have b : 2 * (s.erase i).card + 1 = Fintype.card R := by omega
    simp [termAt,column,hi,row_eval _ _ _ b,sub_eq_add_neg]
  · apply sum_eq_zero
    intro i hi
    have v (b : Bool) : column B s (i,b) = 0 := by_contra (fun z => c (column_size B s _ z))
    simp [v]

theorem column_full [Fintype I] (s : Finset I) (d : Dual F (R → F)) :
    ∑ i, (d (B (i,false)) * column B s (i,false) +
      d (B (i,true)) * column B s (i,true)) = 0 := by
  classical
  rw [← column_kill B s d]
  symm
  exact sum_subset (subset_univ _) (fun i _ n => by simp [outside B s i n])

end NR15.Tier.Exterior
