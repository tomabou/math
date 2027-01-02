import NR15.Flag.ParcelSignal

/-! Each coefficient used while filling the transposed pair
table or a direct trial row has a fixed arithmetic program. -/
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

abbrev Point (F : Type) := (Port F × ℕ) × ℕ
theorem fixed_pulse : Fixed F (fun z : Point F => pulse z.1.1 z.1.2 z.2) := by
  have d : Fixed F (fun z : Point F =>
      Bottom.depth (place z.1.1 (z.1.1.1.2.2.1 z.2))) := by circuit
  exact Probe.fixed_pairAt Fixed.var.fst.fst.fst.fst.fst.fst d Fixed.var.fst.snd Fixed.var.snd

theorem fixed_secondary : Fixed F (fun z : Point F => secondary z.1.1 z.1.2 z.2) := by
  let t := fun z : Point F => clock z.1.1 z.1.2
  let w := fun z : Point F => place z.1.1 (t z)
  let v := fun z : Point F => z.1.1.1.2.1.2 (t z)
  have r : Fixed F (fun z => Bottom.pivot (w z)) := by unfold w t; circuit
  have d : Fixed F (fun z => Bottom.depth (w z)) := by unfold w t; circuit
  have h : Fixed F (fun z => ((w z).1,(w z).2,(v z).1)) := by unfold w v t; circuit
  have g : Fixed F (fun z => z.1.2 - (v z).2) := by unfold v t; circuit
  have q := Pale.Slip.fixed_query h g Fixed.var.snd
  have b := Probe.fixed_trialAt h.fst.fst d Fixed.var.snd r
  exact Fixed.by_test (t:=fun z : Point F => z.1.1.2.1.2.2 = true) (by circuit)
    (Fixed.by_test (Fixed.var.snd.eq r) (Fixed.lit 0) q) b

variable {a : ι → Port F}
theorem paid_probe (b : Budget T) (h : ∀ i, area (flip (a i).2.1) ≤ T i) :
    Paid F a (probe ∘ a) T :=
  Fixed.payRect (show Fixed F (fun z : Port F => D (flip z.2.1)) by circuit)
    (show Fixed F (fun z : Port F => W (flip z.2.1)) by circuit)
    fixed_pulse a b (fun i => area_covers (h i))

theorem paid_call (b : Budget T) (h : ∀ i, area (flip (a i).2.1) ≤ T i) :
    Paid F a (call ∘ a) T := by
  have f : Fixed F (fun z : Port F × Grid F =>
    (((flip z.1.2.1,z.1.1.1,z.2),z.1.2.2) : Cascade F)) := by unfold flip; circuit
  exact (Paid.input.pair (paid_probe b h)).thenFixed f b

end NR15.Flag.Ordered.Bottom.Pass.Parcel
