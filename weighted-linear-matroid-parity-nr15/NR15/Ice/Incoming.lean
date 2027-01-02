import NR15.Ice.Base
import NR15.Tier.QgSource
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ice

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew NR53.Branched.Rescan.Period
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages.Compressed
open NR53.Contacts.Remap NR53.Phys.Reader.Collect.Balance
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m N H D : I → ℕ} {U : I → ℝ}
  {k n h d p : ℕ} {y : Cabinet F} {b : Tableau F} {t : ℝ}

variable {z₀ : I → Cabinet F}
open NR15.Bar (Grant PaidRead charge)

open NR53.Phys.Reader.Collect.Splitter
theorem sample_eq {b₀ : Cabinet F} (e : Match y b₀) (l : Lists F) :
    samples b₀.2 l = samples y.2 l := by
  have p (i) : probe (b₀.2 i) = probe (y.2 i) := by
    rw [← probe_thin,← (e.dark i).thin,probe_thin]
  have z (j) : prepend b₀.2 l j = prepend y.2 l j := by
    funext s
    simp only [prepend,sampleAt,p]
  simp only [samples,reverseWalk,z,sampleAt,p]

theorem pay_incoming (e : ∀ i, Match (z i) (z₀ i)) (a : ∀ i, Grant (m i) (z i) (x i) (N i) (H i) (D i) (U i)) :
    Paid F (fun i => (z₀ i,x i)) (fun i => incoming (m i) (z i) (x i)) U := by
  let A := fun i => operand (m i) (z i) (x i)
  let M := fun i => (z₀ i).2
  let h := fun i => Roll.depth (Roll.layer (z i))
  have w := fun i => Canvas.open_input (a i).read.valid
  have p := fun i => Canvas.grant (w i) (a i).parts
  have q := (pay_thin e a).snd.seq
    ((canvas_layout A (fun _ => []) w D h p).mono (fun i => (a i).bill))
  have v := (Paid.input.fst.snd.pair q).seq
    ((paid_samples (fun i => (M i,packetStart (A i))) h (fun i j t => by rw [← ((e i).dark j).depth];exact (a i).read.limit j t)).mono
      (fun i => (p i).samples.trans (a i).bill))
  have r := v.congr (fun i => sample_eq (e i) (packetStart (A i)))
  exact (q.pair r).seq ((Transit.paid_priorRows _).mono (fun i => (a i).turn))

variable {a₁ a₂ a₃ a₄ a₅ : I → ℕ}

theorem incoming_run (e : ∀ i, Match (z i) (z₀ i)) (u : ∀ i, PaidRead (a₁ i) (a₂ i) (a₃ i) (a₄ i) (a₅ i) (z i) (x i)) :
    Paid F (fun i => (z₀ i,x i)) (fun i => incoming (a₁ i) (z i) (x i))
      (fun i => (charge (a₃ i) (a₄ i) (a₅ i) : ℝ)) := by
  choose j g using (fun i => (u i).grant)
  exact pay_incoming e g



end NR15.Ice
