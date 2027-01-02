import NR15.Flag.TagReady

/-! The interpreter has constant cost per traversed link, including
the membership test for suppressing repeated output labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.TagTree
open NR53 NR15.Run NR15.Root.DNS Finset RangeCheck
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k l n m a b c : ℕ}
    {ι : Type*} {T : ι → ℝ} {S Q : Finset ℕ}

abbrev Input := Array × ℕ × ℕ
variable {b : ι → Input}

theorem paid (u : Budget T) (e : ∀ i, ((b i).2.2:ℝ) ≤ T i) :
    Paid F b (fun i => read (b i).1 (b i).2.1 (b i).2.2) T := by
  have q := payScan (F:=F) Fixed.var.snd.snd
    (show Fixed F (fun z : Input => beginAt z.2.1) by circuit)
    (show Fixed F (fun z : (Input × ℕ) × State => step z.1.1.1 z.2)
      by unfold step put; circuit) u e
  exact q.snd.fst

end NR15.Flag.TagTree
