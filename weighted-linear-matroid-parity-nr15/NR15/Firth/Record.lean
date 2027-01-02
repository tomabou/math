import NR15.Firth.Access
import NR15.Cone.Lamp
import NR15.Tier.ArPaid
import NR15.Contact.Address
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


abbrev width (u : Branched.Sheet F) := u.1.1.1.1.1.1
abbrev rows (u : Branched.Sheet F) := u.1.1.1.1.1.2
abbrev pre (u : Branched.Sheet F) := Restart.normalized u.1 (tale u)

def strip (u : Branched.Sheet F) : Forest.Splice.Strip F :=
  (Cone.physical (width u) (pre u).1 (pre u).2,
   (Middle.press (width u) (pre u).1 (pre u).2).2.2)

def mask (u : Branched.Sheet F) := bits (realSwitch u.2.1)
def raw (h : ℕ) (u : Branched.Sheet F) (g : Grid F) :=
  Cone.sentRows (width u) (rows u) h (pre u).1 (pre u).2 (mask u) g

def route (h : ℕ) (u : Branched.Sheet F) (g : Grid F) :=
  Arch.run (Contact.feed u) (raw h u g) (Contact.order (Restart.sent u))

def Permit (u : Branched.Sheet F) (c h k : ℕ) :=
  Hull.Permit (width u) (rows u) c h k (strip u).1 (strip u).2.1 (strip u).2.2 (mask u)

variable {δ : ℝ} {G K : I → ℕ} {B : I → ℝ}

theorem paid_strip (a₀ : ∀ i, Measures (a i))
    (v : ∀ i, Press.Grant δ (a i) (H i) (N i) (K i) (G i) (B i))
    (e : ∀ i, B i ≤ T i)
    (y : ∀ i, Bar.Grant (width (a i)) (shelf (a i)) (tale (a i)) (N i) (H i) (D i) (T i)) :
    Paid F (fun i => Restart.limited (a i)) (fun i => strip (a i)) T := by
  have b := (Restart.control_input a (fun i => (v i).old.runs)).mono
    (fun i => (v i).openTime.trans (e i))
  have c := pay_raw a₀ y b
  have q := Paid.input (F:=F) (a:=fun i => Restart.limited (a i)) (T:=T)
  have k := q.fst.fst.fst.fst.fst.fst
  exact (b.snd.fst.pair ((k.pair b.snd.snd.fst.snd).pair c.snd.fst.snd.snd)).pair c.snd.snd


end NR15.Firth
