import NR15.Flag.PassPatchLine

/-! Scatter the active rows and assemble the stage records
once, prior to applying the fast replay. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset Numerical Pale
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ} {N n i j k l s v w a b : ℕ}
namespace Patch


variable {x : I → Request F} (t : Budget T) (g : ∀ i, (labor (x i):ℝ) ≤ T i)

include t g
theorem paid_refresh : Paid F x (refresh ∘ x) T := by
  let n := fun i => (x i).2.1.1
  let s := fun i => scan (x i).2.2 (fun j y =>
    let r := (x i).2.1.2 j
    store y r (altered (x i) r))
  let w := fun i => ((cost (x i).1.1+1:ℕ):ℝ)
  have b : Budget w := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  refine Paid.loop (n:=n) (s:=s) t b 1 ?_
    (Fixed.var.snd.fst.fst.paid _ t) (Fixed.var.snd.snd.paid _ t) ?_
  · intro i
    simp only [Nat.cast_one,one_mul]
    unfold n w
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans (g i)
  let X := (Request F × ℕ) × Grid F
  let d := fun x : X => x.1.1.2.1.2 x.1.2
  let z := fun j : Tick n => ((x j.1,j.2.val),s j.1 j.2.val)
  have u : Budget (fun j : Tick n => w j.1) := fun _ => b _
  have e : Fixed F d := by unfold d; circuit
  have m : Fixed F (fun x : X => ((x.1.1.1,d x,x.1.1.2.2 (d x)) : Row F)) := by unfold d; circuit
  have f := (m.paid z u).seq (paid_line u (fun _ => Nat.cast_le.mpr (Nat.le_succ _)))
  exact ((Paid.input.pair f).thenFixed
    (Fixed.var.fst.snd.put (Fixed.var.fst.seq e) Fixed.var.snd) u)

theorem paid_job : Paid F x (job ∘ x) T := by
  have l : ∀ i, (steps (x i).1.1:ℝ) ≤ T i := fun i =>
    (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))).trans (g i)
  have a : Fixed F (fun x : Request F => steps x.1.1) := by circuit
  have z : Fixed F (fun _ : Request F => blank F) := by unfold blank Script.blank; circuit
  have y : Fixed F (fun x : Request F × ℕ =>
    actions (archive x.1.1.1) (mode x.1.1.1) (first x.1.1.1+x.2)) := by
    unfold actions action; circuit
  exact ((a.paid x t).pair (a.payTab z y x t l)).pair
    ((Fixed.var.snd.fst.paid _ t).pair (paid_refresh t g))

end Patch
end NR15.Flag.Ordered.Bottom.Pass
