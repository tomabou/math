import FastLDMI.Global.Finder.Large

/-! # Total unmarked losses during a full physical repricing -/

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

theorem by_root (a : Brook.Audit n P Q D C h q L τ y) :
    ∑ i ∈ C, expend n D C (tree h q τ) y i ≤ 4*(n:ℤ)*(C ∩ D).card := by
  induction a with
  | skip =>
    refine le_trans (b:=0) (sum_nonpos fun _ _ => ?_) (by positivity)
    rw [expend,add_sub_cancel_right]
    exact missing_le (suffix ..)
  | @small C h q L τ w s g e =>
    refine (sum_le_sum (s:=C) (fun _ v => small_expend g e s v)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    push_cast
    have h' : (C.card:ℤ) ≤ n := by exact_mod_cast s
    calc
      _ ≤ (n:ℤ) * (4 * (C ∩ D).card) := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = _ := by ring
  | @large C h q L l f x B y S Z k hit b w _ t ih =>
    refine (sum_le_sum (s:=C) (fun _ v => fork_expend b k (Tide.walk t) hit v)).trans ?_
    rw [sub_expend w,← sub_card w.old.toSurface,Finset.mul_sum]
    exact sum_le_sum ih

variable {S : V → Answer V K} {Z : V → Matrix V V K}
theorem joined_expend (w : Children r P Q C x L S Z)
    (a : ∀ j ∈ sons C x.m, Brook.Audit n P Q D (part C x.m j) j x.q L (x.nodes j) (S j).out) :
    ∑ i ∈ C, expend n D C x (Small.start C x S) i ≤ 4*(n:ℤ)*(C ∩ D).card := by
  rw [sub_expend w,← sub_card w.old.toSurface,Finset.mul_sum]
  exact sum_le_sum fun i p => by_root (a i p)

end Path

end
end FastLDMI.Global.Finder
