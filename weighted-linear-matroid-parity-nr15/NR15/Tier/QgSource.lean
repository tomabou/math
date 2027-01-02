import NR15.Bar.Make
import NR53.TieLabMidDispatch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bar

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew NR53.Branched.Rescan.Period
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages.Compressed
open NR53.Contacts.Remap NR53.Phys.Reader.Collect.Balance
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m N H D : I → ℕ} {U : I → ℝ}
  {k n h d p : ℕ} {y : Cabinet F} {b : Tableau F} {t : ℝ}


theorem Grant.turn (a : Grant n y b k h d t) :
    Pencil.turnCost n (incoming n y b).1.2 ≤ t := by
  have r := a.parts.rank
  have g := a.parts.size
  have e := Transit.former_count a.read.valid y.2
  unfold Canvas.slots Canvas.runs at r g
  have f : (incoming n y b).1.2 + 1 ≤ h*h := by
    let l := (operand n y b).1
    change 0+2*(4*(Bands.rowSet n l).card+2+0)+1 ≤ _ at r
    change (incoming n y b).1.2 ≤ 4*(Bands.rowSet n l).card+2 at e
    omega
  have o : n + 1 ≤ k := by
    change n+2*(_+2+0)+1 ≤ _ at g
    omega
  refine le_trans ?_ a.bill
  unfold Pencil.turnCost Canvas.bill
  simp only [Nat.cast_zero,add_zero]
  have c : ((incoming n y b).1.2:ℝ)+1 ≤ (h:ℝ)*h := by exact_mod_cast f
  have v : (n:ℝ)+1 ≤ k := by exact_mod_cast o
  calc
    _ ≤ (h:ℝ)*h*k := mul_le_mul c v (by positivity) (by positivity)
    _ ≤ 200*(k:ℝ)*h*h := by linarith [show 0 ≤ (h:ℝ)*h*k by positivity]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)

theorem pay_incoming (a : ∀ i, Grant (m i) (z i) (x i) (N i) (H i) (D i) (U i)) :
    Paid F (fun i => (z i,x i)) (fun i => incoming (m i) (z i) (x i)) U := by
  let A := fun i => operand (m i) (z i) (x i)
  let M := fun i => (z i).2
  let h := fun i => Roll.depth (Roll.layer (z i))
  have w := fun i => Canvas.open_input (a i).read.valid
  have p := fun i => Canvas.grant (w i) (a i).parts
  have q := (pay_thin a).snd.seq
    ((canvas_layout A (fun _ => []) w D h p).mono (fun i => (a i).bill))
  have v := (Paid.input.fst.snd.pair q).seq
    ((paid_samples (fun i => (M i,packetStart (A i))) h (fun i => (a i).read.limit)).mono
      (fun i => (p i).samples.trans (a i).bill))
  exact (q.pair v).seq ((Transit.paid_priorRows _).mono (fun i => (a i).turn))

variable {a₁ a₂ a₃ a₄ a₅ : I → ℕ}

theorem incoming_run (u : ∀ i, PaidRead (a₁ i) (a₂ i) (a₃ i) (a₄ i) (a₅ i) (z i) (x i)) :
    Paid F (fun i => (z i,x i)) (fun i => incoming (a₁ i) (z i) (x i))
      (fun i => (charge (a₃ i) (a₄ i) (a₅ i) : ℝ)) := by
  choose j g using (fun i => (u i).grant)
  exact pay_incoming g

end NR15.Bar

