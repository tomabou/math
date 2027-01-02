import NR15.Flag.Harbor

/-! Uniform readout for a chosen set of active components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Summit
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}



abbrev Input (F : Type) := Course.Task F × Mem Bool
def Proves (J : Relay.Solver F) (δ : ℝ) (a : Input F) (b : Mixed.Display F) (t : ℝ) :=
  ∃ z, Course.Solves J δ a.1 z t ∧
    Fits δ (load a.1.1 z a.1.2.1 a.1.2.2.1,a.2) t ∧
    showAt (load a.1.1 z a.1.2.1 a.1.2.2.1,a.2) = b

theorem bill (pos : 0 < δ) (J : Relay.Solver F) : Bill F (Proves J δ) := by
  apply Bill.uniform
  intro I a b T h
  choose z p w e using h
  have u : Budget T := fun i => (w i).1.1
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have g := x.fst.seq (Summit.paid_load pos u p)
  exact ((g.pair x.snd).seq (paid pos w)).congr e

end NR15.Flag.Ordered.Bottom.Pass.Harbor
