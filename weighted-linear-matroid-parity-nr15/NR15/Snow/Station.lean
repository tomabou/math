import NR15.Shell.Paid
import NR15.Snow.Press
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Snow


open NR53 NR53.Front NR53.Phys NR53.Phys.Uncut NR53.Branched
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched.Rescan.Renew NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k d : ℕ}
  {m j Q : I → ℕ} {o : I → Raise.Done F} {l : I → Mem ℕ}
  {V : I → Grid F} {U : I → ℝ} {out : Raise.Done F} {t : ℝ}


def tax (n d : ℕ) (out : Raise.Done F) :=
  Runs.Short.tapeTime (clip n d out.1 out.2.1) out.2.2.1

def station (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) : Fast.Input F :=
  (Shell.erase (folio n d labels out),indexes n d out)

theorem timing (labels : Mem ℕ) :
    Fast.timing (station n d labels out) ≤ tax n d out := by
  let a : Restart.Copy F := (clip n d out.1 out.2.1,((fun _ => 0),labels,fun _ => 0),fun _ => 0)
  exact (Fast.time_le (a,out.2.2)).trans (Runs.Short.tape_room _ _).2.1

theorem covers (f : tax n d out ≤ t) : 1 ≤ t ∧ (n:ℝ) ≤ t := by
  have a := (Fast.time_room (station n d (fun _ => 0) out)).2.1.trans ((timing _).trans f)
  exact ⟨(le_add_of_nonneg_left (by positivity)).trans a,
    (le_add_of_nonneg_right zero_le_one).trans a⟩

theorem form (f : ∀ i, tax (m i) (j i) (o i) ≤ U i) :
    Paid F (fun i => ((m i,j i),o i)) (fun i => formToRead (m i) (j i) (o i)) U := by
  let z := fun i => ((m i,j i),o i)
  have p := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Raise.Done F)
  have x := p.fst.fst.payTab (.num 0) Fixed.right z (fun i => (covers (f i)).1)
    (fun i => (covers (f i)).2)
  have q := Paid.input (F:=F) (a:=z) (T:=U)
  exact ((q.fst.pair (x.pair x)).pair (q.snd.fst.pair q.snd.snd.fst)).pair q.snd.snd.snd

theorem pay_station (g : ∀ i, FormReady (m i) (j i) (o i))
    (f : ∀ i, tax (m i) (j i) (o i) ≤ U i) (l : I → Mem ℕ) :
    Paid F (fun i => ((m i,j i),l i,o i))
      (fun i => station (m i) (j i) (l i) (o i)) U := by
  let z := fun i => ((m i,j i),l i,o i)
  let y := fun i => formToRead (m i) (j i) (o i)
  have b := Paid.input (F:=F) (a:=z) (T:=U)
  have v : Paid F z y U := (b.fst.pair b.snd.snd).seq (form f)
  have t := v.seq ((Runs.Short.pay_tape y g).mono f)
  have q := v.seq ((Fast.paid_spans y).mono f)
  have a := Fixed.var (F:=F) (X:=Preparing F × Replace.Packet F)
  have u := a.fst
  have s := fixed_page u.fst.fst u.fst.snd u.snd.fst u.snd.snd.fst.snd a.snd
    (Fixed.lit 0).empty.empty.empty
  exact ((b.pair t).thenFixed s (fun i => (covers (f i)).1)).pair q


end NR15.Snow
