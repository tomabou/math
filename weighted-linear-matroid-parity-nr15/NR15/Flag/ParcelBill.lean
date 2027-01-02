import NR15.Flag.ParcelSeedBill

/-! One entry point for chronological solution of a level,
including all its physical probe construction. -/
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

variable {a : ι → Source F} (pos : 0 < δ) (ok : ∀ i, Ready δ (a i))
    (pay : ∀ i, dueCost δ (a i).1.2.1 (a i).1.2.2.1 (a i).1.1.2 ≤ T i)

include pos ok pay in
theorem paid_feed : Paid F a (feed ∘ a) T := by
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  exact x.fst.pair (((paid_bankAt pos ok pay false).pair
    (paid_bankAt pos ok pay true)).pair (paid_arrange pos ok pay).fst.snd)

def budgetAt (δ : ℝ) (a : Source F) := dueCost δ a.1.2.1 a.1.2.2.1 a.1.1.2
def Run (J : Relay.Solver F) (δ : ℝ) (a : Source F × Archive F) (g : Archive F) (t : ℝ) :=
  Ready δ a.1 ∧ budgetAt δ a.1 ≤ t ∧ Wave.Launch J δ (signal a) g t

include pos in
theorem bill (J : Relay.Solver F) : Bill F (Run J δ) := by
  apply Bill.uniform
  intro I x y T h
  let q := fun i => (x i).1
  have e : ∀ i, Ready δ (q i) := fun i => (h i).1
  have f := paid_feed pos e (fun i => (h i).2.1)
  have s := (paid_seed pos e (fun i => (h i).2.1) false).pair
    (paid_seed pos e (fun i => (h i).2.1) true)
  have p := Paid.input (F:=F) (a:=x) (T:=T)
  have v : Paid F x (signal ∘ x) T := ((p.fst.seq f).pair p.snd).pair (p.fst.seq s)
  exact v.seq ((Wave.paid_launch pos J).paid (fun i => (h i).2.2))

end NR15.Flag.Ordered.Bottom.Pass.Parcel
