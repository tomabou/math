import NR15.Flag.PassPatch

/-! A numerical row only pays for the patch widths in the
chosen segment. Dark-only rows pay one unit per time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset Numerical Pale
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ} {N n i j k l s t v w a b : ℕ}
namespace Patch


abbrev Row (F : Type) := (Scene F × Mask F) × ℕ × Mem F
def build (x : Row F) := add x.1.1 x.1.2 x.2.1 x.2.2
def row (x : Row F) := line x.1.1 x.1.2 x.2.1 x.2.2

theorem paid_line {x : I → Row F} (t : Budget T)
    (g : ∀ i, (cost (x i).1.1 : ℝ) ≤ T i) :
    Paid F x (row ∘ x) T := by
  let n := fun i => steps (x i).1.1
  let w := fun i j => ((length (x i).1.1 (first (x i).1.1+j)+1 : ℕ):ℝ)
  have u : ∀ i j, j < n i → 1 ≤ w i j :=
    fun i j _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  refine Paid.amortized (n:=n) (s:=fun i => build (x i)) t u 1 ?_
    (Fixed.var.fst.fst.fst.snd.snd.paid _ t) (Fixed.var.snd.snd.paid _ t) ?_
  · intro i
    simp only [Nat.cast_one,one_mul]
    simpa only [cost,w,n,Nat.cast_sum] using g i
  let X := (Row F × ℕ) × Mem F
  let d := fun x : X => first x.1.1.1.1 + x.1.2
  let z := fun j : Tick n => ((x j.1,j.2.val),build (x j.1) j.2.val)
  have y : Budget (fun j : Tick n => w j.1 j.2.val) := fun j => u _ _ j.2.isLt
  have a : Fixed F (fun x : X => length x.1.1.1.1 (d x)) := by unfold length d; circuit
  have b : Fixed F (fun x : X × ℕ =>
    atTime x.1.1.1.1.1 (d x.1) + x.2) := by unfold atTime address d; circuit
  have v : Fixed F (fun x : X × ℕ =>
    value x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2.1 (d x.1) x.2) := by
    unfold value Batch.estimate peek d; circuit
  exact pay_scatter (a:=z) a b v Fixed.var.snd y
    (fun _ => Nat.cast_le.mpr (Nat.le_succ _))

end Patch
end NR15.Flag.Ordered.Bottom.Pass
