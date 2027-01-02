import NR15.Flag.ParcelAssign

/-! Compilation of the full address directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

theorem paid_build {a : ι → Root F} {r : ι → ℕ} (h : ∀ i, Bounded (a i) (r i)) :
    Paid F a (build ∘ a) (fun i => cost (a i).2 (r i)) := by
  let n := fun i => size (a i).1
  let U := fun i => unit (a i).2
  let T := fun i => cost (a i).2 (r i)
  have b : Budget T := fun i => floor _ _
  have x : Budget U := fun i => one _
  have p : Fixed F (fun z : Root F => size z.1) := by circuit
  have q : Fixed F (Parcel.first (F:=F)) := by unfold first; circuit
  refine Paid.loop (n:=n) (s:=partialAt ∘ a) b x 1 ?_
    (p.paid a b) (q.paid a b) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (h i).1).trans
      (le_add_of_nonneg_right zero_le_one)) (zero_le_one.trans (one _))
  exact paid_assign (fun _ => x _)
    (fun j => sort_le ((h j.1).2 _ j.2.isLt).1)
    (fun j => (Nat.cast_le.mpr ((h j.1).2 _ j.2.isLt).2.1).trans (bound _))
    (fun j => extra_le ((h j.1).2 _ j.2.isLt).2.2)

end NR15.Flag.Ordered.Bottom.Pass.Parcel
