import NR15.Islet.Ready
import NR15.Islet.Pairing
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
open NR15.Rake
variable {s : ι → Work F} (ok : ∀ i, Allowed (s i).1 (s i).2 (T i))
include ok


theorem pay_scan (z : ∀ i, Closed (s i).1 (s i).2) :
    Paid F s (fun i => scanAll (s i).1) T := by
  have b : Budget T := fun i => (ok i).one
  have p := fun i => (ok i).total
  have q := fun i => (ok i).black
  have y := Paid.input (a:=s) (F:=F) (T:=T)
  have t := y.fst.seq (setup_cost _ b p q)
  let a := fun i => draft (s i).1 (s i).2
  let d := fun i => seed (s i).1 (s i).2
  have u := pay_core a d (T:=fun i => (400:ℕ)*T i)
    (fun i => (z i).core (ok i).fit) (fun i => (ok i).fit) (fun i => (ok i).cost)
  have h := ((pay_draft ok).pair (pay_seed ok)).seq (u.grow 400 (fun _ => le_rfl))
  have r := (y.snd.pair y.fst.fst.fst).pair (t.pair h)
  exact (r.seq (pay_merge _ b p)).congr fun i => (z i).endScan _


end NR15.Islet
