import FastLDMI.Global.Finder.ChargePath

/-! # Opening a retained branch in a large repair spends its lost rank -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

open Small Tower
variable {S : V → Answer V K} {Z : V → Matrix V V K}

theorem fork_expend (b : Branch P (inside C) h q L l f x.toBed M)
    (s : n < C.card) (w : Tide C y z l) (m : (C ∩ D).Nonempty) (p : i ∈ C) :
    expend n D C (Rise.crown h q l f x) z i ≤ expend n D C x y i := by
  have u := missing_spec (quiet D (path C x i)) (path C y i)
  have d := missing_le (u.trans (w.rank_loss p n))
  rw [expend,expend,at_fork m,Balance.reaches b s p]
  omega

theorem local_expend (s : Keep E C x y) {z₀ : Store V K} (t : Keep E C z z₀)
    (p : i ∈ E) (k : E ⊆ C) :
    expend n D E x z i = expend n D C y z₀ i := by
  rw [expend,expend,kept s p,kept t p,kept_rank s p k,kept_rank t p k]

theorem sub_expend (z : Children r P Q C x L S Z) (n : ℕ) (D : Finset V) :
    ∑ i ∈ C, expend n D C x (Small.start C x S) i =
      ∑ j ∈ sons C x.m, ∑ i ∈ part C x.m j,
        expend n D (part C x.m j) (Balance.old x j) (S j).out i := by
  rw [← (Balance.before z.old.toSurface).total]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i p => ?_
  exact (local_expend (Balance.old_piece C x j) (Balance.new_piece z j) p (smaller ..)).symm

theorem sub_card (z : Surface P (inside C) x.toBed L) (D : Finset V) :
    ∑ j ∈ sons C x.m, ((part C x.m j ∩ D).card:ℤ) = (C ∩ D).card := by
  have h (C : Finset V) : ((C ∩ D).card:ℤ) = ∑ i ∈ C, if i ∈ D then (1:ℤ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
  simp only [h]
  exact (Balance.before z).total _

end Path

end
end FastLDMI.Global.Finder
