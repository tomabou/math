import NR15.Tier.LfRunning
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open NR53 NR15 NR15.Ruler Finset Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {solver : Sparse.Input F → Sparse.Stage F}
set_option maxHeartbeats 800000
open Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Postorder Postorder.Split Contacts.Remap Observed
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {u : Cursor F} {fees : Data F → ℕ → ℝ}
  {domain : Data F → Prop}

variable {A : Type} {a : A → Cursor F} (iss : Issuer F) (g : HotSolves solver)
  (w : ∀ D j, 0 ≤ fees D j) (s : ComponentPaced solver domain fees)
include iss g w s


theorem paced_pass (v : A → Log.Ledger F) (h : ∀ i, domain (a i).1)
    (b : ∀ i, Ready (a i).1) (t : ∀ i, (a i).2 < (a i).1.size) :
    Paced F (fun i => (a i,v i))
      (fun i => Log.ledger (a i).ids.2.1 (v i) (issueLog solver (a i).1 (a i).2))
      (fun i => Cursor.charge fees (a i)) (fun i => (a i).depth) := by
  let T := fun i => Cursor.charge fees (a i)
  let Q := fun i => (a i).depth
  have e := fun i => Cursor.base_le w (a i)
  have p := ((Cursor.base_ids a).snd.fst.mono e).paced Q
  have q := paced_issueLog iss g w s h b t
  have o := Paced.input (F:=F) (a:=fun i => (a i,v i)) (T:=T) (Q:=Q)
  have r := (o.fst.seq p).pair (o.snd.pair (o.fst.seq q))
  let B := fun i => 100*(a i).base
  have z : Budget B := fun i => by dsimp [B]; linarith [(a i).base_pos]
  have l := Paid.input (F:=F) (a:=fun i => ((a i).ids.2.1,v i,issueLog solver (a i).1 (a i).2))
    (T:=B)
  exact r.thenPaid ((Log.ledger_paid l.fst l.snd.fst l.snd.snd z
    (fun i => fits_issueLog (u:=a i) iss g (b i) (t i))).grow 100
      (fun i => by simp only [Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_left (e i) (by norm_num)))

theorem paced_archive {a : A → Data F} (h : ∀ i, domain (a i)) (z : ∀ i, Ready (a i)) :
    Paced F a (fun i => archiveAll solver (a i))
      (fun i => (a i).tariff (fees (a i))) (fun i => (a i).depth) := by
  let T := fun i => (a i).tariff (fees (a i))
  let Q := fun i => (a i).depth
  let l := fun i => (a i).size
  let U := fun i => (a i).installment (fees (a i))
  have b : Budget T := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (Data.fee_room (w (a i)))
  have p := Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)
  refine Paced.amortized (s:=fun i => archive solver (a i)) (U:=U) (n:=l)
    b (fun i j _ => Cursor.charged w (a i,j)) 1
    (fun i => by simpa [U,T,l] using Data.amortized (z i) (fees (a i)))
    p.fst.fst.snd.fst.fst ((fixed_zeroLog.paid a b).paced Q) ?_
  exact paced_pass (a:=fun j : Tick l => (a j.1,j.2.val)) iss g w s
    (fun j => archive solver (a j.1) j.2.val)
    (fun j => h j.1) (fun j => z j.1) (fun j => j.2.isLt)

theorem ComponentPaced.archive {a : ι → Data F} (h : ∀ i, domain (a i)) (z : ∀ i, Ready (a i)) :
    Paced F a (fun i => archiveAll solver (a i))
      (fun i => (a i).tariff (fees (a i))) (fun i => (a i).depth) := by
  let X := {D : Data F // domain D ∧ Ready D}
  exact (paced_archive (a:=fun i : X => i.val) iss g w s (fun i => i.property.1)
    (fun i => i.property.2)).pull (fun i => ⟨a i,h i,z i⟩)

end NR53.Repair.Actual.Forest.Review
