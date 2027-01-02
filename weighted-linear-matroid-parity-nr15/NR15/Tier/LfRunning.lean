import NR15.Tier.LeCapacity
import NR15.Tier.LdDemand
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open NR53 NR15 NR15.Ruler Finset Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {solver : Sparse.Input F → Sparse.Stage F}
set_option maxHeartbeats 280000
open Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Postorder Postorder.Split Contacts.Remap Observed
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {u : Cursor F} {fees : Data F → ℕ → ℝ}
  {domain : Data F → Prop}


theorem fixed_zeroLog {X : Type} : Fixed F (fun _ : X => zeroLog F) := by
  have e : Fixed F (fun _ : X => Log.empty F) :=
    (Fixed.num 0).pair ((((Fixed.num 0).pair (.num 0)).pair (.lit 0)).empty)
  exact (e.pair e).pair (e.pair e)


variable {A : Type} {a : A → Cursor F} (iss : Issuer F) (g : HotSolves solver)
  (w : ∀ D j, 0 ≤ fees D j) (s : ComponentPaced solver domain fees)
include iss g w s

theorem paced_receipt (h : ∀ i, domain (a i).1) (b : ∀ i, (a i).Fired) :
    Paced F a (fun i => receipt (a i).input ((a i).stage solver) ((a i).1.demand (a i).2))
      (fun i => Cursor.charge fees (a i)) (fun i => (a i).depth) := by
  let Q := fun i => (a i).depth
  have e := fun i => Cursor.base_le w (a i)
  have c := fun i => capacity iss g (b i).1
  have p := (Cursor.base_gather (a₀:=a) (fun i => (b i).1)).mono e
  have q := ((Cursor.paid_demand a).mono e).paced Q
  have f : Budget (fun i => 100*(a i).base) := by
    intro i
    linarith [(a i).base_pos]
  exact (p.pair ((s a h b).pair q)).thenPaid
    ((pay_receipt (fun i => (a i).input) (fun i => (a i).stage solver)
      (fun i => (a i).1.demand (a i).2) f
      (fun i => (c i).x) (fun i => (c i).y) (fun i => (c i).rows) (fun i => (c i).matchWidth)).grow
        100 (fun i => by simp only [Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_left (e i) (by norm_num)))

def reportAt (solver : Sparse.Input F → Sparse.Stage F) (u : Cursor F) :=
  receipt u.input (u.stage solver) (u.1.demand u.2)

def selected (solver : Sparse.Input F → Sparse.Stage F) (u : Cursor F) :=
  if u.cold then zeroLog F else reportAt solver u

theorem paced_selected (h : ∀ i, domain (a i).1) (b : ∀ i, (a i).Active) :
    Paced F a (fun i => selected solver (a i))
      (fun i => Cursor.charge fees (a i)) (fun i => (a i).depth) := by
  let Q := fun i => (a i).depth
  have e := fun i => Cursor.charged w (a i)
  have p := ((Cursor.paid_cool a).mono (fun i => Cursor.base_le w (a i))).paced Q
  refine Paced.choose (b:=fun _ => zeroLog F) (d:=fun i => reportAt solver (a i))
    e p ?_ ?_
  · let v := fun i : {i // (a i).cold = true} => a i.val
    exact ((fixed_zeroLog (F:=F)).paid v (fun i => e i.val)).paced _
  exact paced_receipt (a:=fun i : {i // (a i).cold = false} => a i.val)
    iss g w s (fun i => h i.val)
    (fun i => ⟨b i.val,fun d => Bool.false_ne_true (i.property.symm.trans d)⟩)

theorem paced_issueLog (h : ∀ i, domain (a i).1) (b : ∀ i, Ready (a i).1)
    (t : ∀ i, (a i).2 < (a i).1.size) :
    Paced F a (fun i => issueLog solver (a i).1 (a i).2)
      (fun i => Cursor.charge fees (a i)) (fun i => (a i).depth) := by
  let Q := fun i => (a i).depth
  have e := fun i => Cursor.charged w (a i)
  refine Paced.choose (b:=fun i => selected solver (a i))
    (d:=fun _ => zeroLog F) e ((fixed_accept.paid a e).paced Q) ?_ ?_
  · exact paced_selected iss g w s (fun i => h i.val)
      (fun i => ⟨b i.val,Data.live.mpr ⟨t i.val,i.property⟩⟩)
  let v := fun i : {i // (a i).accepted = false} => a i.val
  exact ((fixed_zeroLog (F:=F)).paid v (fun i => e i.val)).paced _

end NR53.Repair.Actual.Forest.Review
