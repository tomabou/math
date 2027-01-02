import NR15.Shore.Twist
import NR15.Bar.Make
import NR15.Run.Compile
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
open NR15.Root.High.Logbook
variable {op : I → Sparse.Diagonal F} {d₀ k₀ : I → ℕ}

open Restart

theorem pay_map (a : I → Branched.Sheet F) (g : ∀ i, runsReady (a i).1) :
    Paid F a (fun i => (Gauge.trim (a i).1.1.1.1.1.1 (initialArchive (a i).1) (a i).2.2.2).2.1)
      (fun i => openTime (a i)) := by
  let U := fun i => openTime (a i)
  let N := fun i => (a i).1.1.1.1.1.1
  let Q := fun i => Reduce.pack (N i) (initialArchive (a i).1)
  let P := fun i => (a i).2.2.2
  have b := fun i => open_bounds (a i)
  have y := Paid.input (F:=F) (a:=a) (T:=U)
  have r := y.fst.seq ((compacted_paid (fun i => (a i).1) g).mono (fun i => (b i).2.1))
  have d := y.fst.fst.fst.fst.fst.fst
  have s := Reduce.Peel.paid_projection N Q P (T:=U) (fun i => (b i).1)
    (fun i => (Nat.cast_le.mpr (ticket_pack _)).trans (b i).2.2.1)
  have k := (d.pair (r.pair y.snd.snd.snd)).seq s

  exact k.snd.fst

def bounded (n : ℕ) (mp : Sparse.Diagonal F) :=
  tab ((0:ℕ),(0:F),(0:F)) n (dial mp)

theorem pay_bounded (t : Budget U) (e : ∀ i, (m i : ℝ) ≤ U i) :
    Paid F (fun i => (m i,op i)) (fun i => bounded (m i) (op i)) U := by
  let W := ℕ × Sparse.Diagonal F
  have f : Fixed F (fun v : W × ℕ => dial v.1.2 v.2) := by unfold dial; circuit
  exact Fixed.left.payTab ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0))) f _ t e

def picking (n : ℕ) (z : Cabinet F) (x : Tableau F) :=
  bounded n (Gauge.trim n (slips z) x.2).2.1

theorem pay_picking (s : ∀ i, PaidRead (m i) (d₀ i) (N i) (H i) (k₀ i) (z i) (x i)) :
    Paid F (fun i => (z i,x i)) (fun i => picking (m i) (z i) (x i))
      (fun i => (charge (N i) (H i) (k₀ i):ℝ)) := by
  choose D a using fun i => (s i).grant
  have p : Budget (fun i => (charge (N i) (H i) (k₀ i):ℝ)) := fun i => (a i).one
  have b := fixed_staging.paid (fun i => (z i,x i)) p
  have v := b.seq
    ((pay_map (fun i => staging (z i) (x i)) (fun i => (a i).read.ready)).mono
      (fun i => (a i).load))
  have h : Paid F (fun i => (z i,x i)) (fun i => (m i,(Gauge.trim (m i) (slips (z i)) (x i).2).2.1))
      (fun i => (charge (N i) (H i) (k₀ i):ℝ)) :=
    (b.fst.fst.fst.fst.fst.fst.pair v).congr (fun i => by rw [← (a i).read.width];rfl)
  exact h.seq (pay_bounded p (fun i => (s i).width))


end NR15.Bar
