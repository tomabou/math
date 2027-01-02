import NR15.Flag.Atlas

/-! Fill a physical probe bank and select the transformed
columns in the two modes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Atlas
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Vault Echo
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

abbrev Task (F : Type) := Frame F × Bool × Grid F

theorem fixed_raw : Fixed F (fun z : (Frame F × ℕ) × ℕ => raw z.1.1 z.1.2 z.2) := by
  let X := (Frame F × ℕ) × ℕ
  have s : Fixed F (fun z : X => panel z.1.1) := by circuit
  have h : Fixed F (fun z : X => rows z.1.1) := by circuit
  have g := Fold.fixed_edgeAt h s.fst.snd Fixed.var.fst.snd Fixed.var.snd
  have l : Fixed F (fun z : X => boss (panel z.1.1) z.1.2) := by circuit
  have m : Fixed F (fun z : X => boss (panel z.1.1) z.2) := by circuit
  exact Fixed.by_test (Fixed.var.fst.snd.eq h)
    (show Fixed F (fun z : X => (Fold.Panel.cabinet (panel z.1.1)).1.1.1.1.2.2.2 z.2)
      by circuit) (Fixed.by_test (l.eq m) (Fixed.lit 0) g)

theorem paid_initial {a : ι → Frame F} (b : Budget T)
    (w : ∀ i, area (p (a i) false) ≤ T i) :
    Paid F a (initial ∘ a) T := by
  have h : Fixed F (fun z : Frame F => D (p z false)) := by circuit
  have l : Fixed F (width (F:=F)) := by unfold width; circuit
  exact h.payRect l fixed_raw a b (fun i => area_covers (w i))

theorem paid_apply {a : ι → Task F} (pos : 0 < δ) (b : Budget T)
    (g : ∀ i, Echo.safe δ (sheet (a i).1 (a i).2.1 (a i).2.2))
    (w : ∀ i, Echo.price δ (p (a i).1 (a i).2.1) (depth (a i).1) ≤ T i)
    (l : ∀ i, area (p (a i).1 (a i).2.1) ≤ T i) :
    Paid F a (fun i => Atlas.apply (a i).1 (a i).2.1 (a i).2.2) T := by
  have e : Fixed F (fun z : Task F => sheet z.1 z.2.1 z.2.2) := by unfold sheet p; circuit
  have v := (e.paid a b).seq (paid_reply pos g w)
  let X := Task F × Grid F
  have d : Fixed F (fun z : X => D (p z.1.1 z.1.2.1)) := by circuit
  have k : Fixed F (fun z : X => W (p z.1.1 z.1.2.1)) := by circuit
  have c : Fixed F (fun z : (X × ℕ) × ℕ => if z.1.1.1.1.2 z.2 then
      z.1.1.2 z.1.2 z.2 else z.1.1.1.2.2 z.1.2 z.2) := by circuit
  exact (Paid.input.pair v).seq (d.payRect k c _ b (fun i => area_covers (l i)))

end NR15.Flag.Ordered.Bottom.Pass.Atlas
