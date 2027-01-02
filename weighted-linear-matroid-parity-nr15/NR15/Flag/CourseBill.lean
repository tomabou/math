import NR15.Flag.CourseInit

/-! One program for the iteration through all packed levels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Course
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo Parcel
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

variable {J : Relay.Solver F}

theorem bill (pos : 0 < δ) (J : Relay.Solver F) : Bill F (Solves J δ) := by
  apply Bill.uniform
  intro I x y T h
  choose Z z f m using fun i => (h i).2
  let n := fun i => count (x i).2.1
  let U := fun i => fare δ (x i).2.1 (x i).2.2.1
  have q := fun i => covers pos (x i).2.1 (x i).2.2.1 (x i).2.2.2
  have w := fun i => (h i).1
  have b : Budget T := fun i => (q i).1.trans (w i)
  have l : Budget U := fun i => floor pos _ _
  have p : Paid F x n T :=
    ((Fixed.var.snd.fst.asInt.paid x b).seq
     (NR53.paid_log F (fun i => (x i).2.1) b
       (fun i => (q i).2.2.1.trans (w i)))).thenFixed (Fixed.var.inc (Fixed.num 1)) b
  have g := paid_start (a:=x) b (fun i => (q i).2.1.trans (w i))
  have d : Paid F x (fun i => Z i (n i)) T := by
    refine Paid.loop (n:=n) (s:=Z) b l 1 ?_ p
      (g.congr (fun i => (z i).symm)) ?_
    · intro i
      rw [Nat.cast_one,one_mul]
      exact (q i).2.2.2.trans (w i)
    exact (paid_step pos J).paid (fun j => m j.1 j.2.val j.2.isLt)
  exact d.congr f

end NR15.Flag.Ordered.Bottom.Pass.Course
