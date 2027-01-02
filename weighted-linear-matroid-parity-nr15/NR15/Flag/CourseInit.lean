import NR15.Flag.CourseCost

/-! Allocate the persistent tag dictionary and advance the
book one level at a time. -/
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

theorem paid_start {a : ι → Task F} (h : Budget T)
    (w₀ : ∀ i, ((a i).2.2.2:ℝ) ≤ T i) :
    Paid F a (beginWith ∘ a) T := by
  have l : Fixed F (fun _ : Task F => TagTree.leaf 0) := by circuit
  have e : Fixed F (fun x : Task F × ℕ => TagTree.leaf x.2) := by circuit
  have m := Fixed.var.snd.snd.snd.payTab l e a h w₀
  have g : Fixed F (fun x : Task F × TagTree.Array =>
      ((x.1.2.1+x.1.2.2.2,((fun _ => dummy,x.2),fun _ => blank F),
        fun _ => (0,((fun _ => dummy,fun _ => TagTree.leaf 0),fun _ => blank F))) : State F)) := by
    unfold dummy blank Patch.blank Script.blank
    circuit
  exact (Paid.input.pair m).thenFixed g h

abbrev Cursor (F : Type) := (Task F × ℕ) × State F

theorem paid_step (pos : 0 < δ) (J : Relay.Solver F) : Bill F (Step J δ) := by
  apply Bill.uniform
  intro I x y T h
  choose G p m using h
  have b : Budget T := fun i => (Parcel.budget _ _ _ pos).trans (p i).2.1
  have g : Fixed F (fun z : Cursor F => payload z.1.1 z.1.2 z.2) := by
    unfold payload Parcel.inputAt; circuit
  have a := (g.paid x b).seq ((Parcel.bill pos J).paid p)
  have f : Fixed F (fun z : Cursor F × Archive F =>
      storeAt z.1.1.1 z.1.1.2 z.1.2 z.2) := by
    unfold storeAt address; circuit
  exact ((Paid.input.pair a).thenFixed f b).congr (fun i => (m i).symm)

end NR15.Flag.Ordered.Bottom.Pass.Course
