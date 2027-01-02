import NR15.Firth.Record
import NR15.Firth.Face
import NR15.Arch.Pay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Branched
open NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Postorder NR53.Postorder.Split
open NR53.Postorder.Split.Pages.Compressed NR53.Phys.Reader.Collect.Balance
open NR53.Phys.Reader.Collect.Splitter (probe_thin)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {a : I → Branched.Sheet F} {m N H D R : I → ℕ} {T : I → ℝ}
  {u : Branched.Sheet F} {n c h k : ℕ} {t : ℝ}
variable {s : ℕ}


variable {δ : ℝ} {K Q : I → ℕ} {B : I → ℝ} {X : I → Grid F}

structure Ticket (δ : ℝ) (a : Branched.Sheet F) (N H K Q : ℕ) (t : ℝ) : Prop where
  correct : Measures a
  grant : ∃ b d, Press.Grant δ a H N K d b ∧ b ≤ t
  ready : ∃ d, Bar.Grant (width a) (shelf a) (tale a) N H d t
  certified : Permit a N H Q
  bill : Hull.price δ N H Q ≤ t
  face : (width a:ℝ) ≤ t ∧ (rows a:ℝ) ≤ t ∧ (width a:ℝ)*(rows a) ≤ t
  ends : Arch.Limits (Contact.feed a) (Contact.order (Restart.sent a)) H K

variable (u₀ : 0 < δ) (τ : ∀ i, Ticket δ (a i) (N i) (H i) (K i) (Q i) (T i))
    (x : I → Grid F)
include u₀ τ

set_option maxHeartbeats 1200000 in
theorem paid_raw :
    Paid F (fun i => (Restart.limited (a i),H i,x i))
      (fun i => raw (H i) (a i) (x i)) T := by
  choose B G e c using fun i => (τ i).grant
  choose D y using fun i => (τ i).ready
  have s := paid_strip (fun i => (τ i).correct) e c y
  have w := (paid_mask (fun i => (e i).compile)).mono c
  let z := fun i => (Restart.limited (a i),H i,x i)
  have k := Paid.input (F:=F) (a:=z) (T:=T)
  have u : Budget T := fun i => (e i).compile.one.trans (c i)
  have v : Paid F z (fun i => (width (a i),rows (a i))) T :=
    k.fst.fst.fst.fst.fst.fst
  have b := (v.pair k.snd.snd).seq (paid_front _ u (fun i => (τ i).face))
  have t := (Fixed.bit (F:=F) true).paid z u
  have r := Hull.paid u₀ (fun i => (τ i).certified) (fun _ => true)
    (fun i => Cone.front (width (a i)) (rows (a i)) (x i))
  exact (((v.pair k.snd.fst).pair (k.fst.seq (s.pair w))).pair
    (t.pair b)).seq (r.mono (fun i => (τ i).bill))


end NR15.Firth
