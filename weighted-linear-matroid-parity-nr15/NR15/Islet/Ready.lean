import NR15.Islet.Score
import NR15.Islet.Weights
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


theorem pay_compress :
    Paid F s (fun i => compress (s i).1 (s i).2) T := by
  have b : Budget T := fun i => (ok i).one
  have p := fun i => (ok i).total
  have q := fun i => (ok i).black
  have t := Paid.input (a:=s) (F:=F) (T:=T)
  have v := (t.pair (pay_main s b p q)).seq (pay_names _ b p)
  exact t.fst.fst.pair (v.pair t.fst.snd.snd)

def seed (x : Front.Data F) (f : Mem Bool) := guard x f (main x f)

theorem pay_seed : Paid F s (fun i => seed (s i).1 (s i).2) T := by
  have b : Budget T := fun i => (ok i).one
  have p := fun i => (ok i).total
  have q := fun i => (ok i).black
  have y := Paid.input (a:=s) (F:=F) (T:=T)
  have t := y.fst.seq (setup_cost _ b p q)
  have w := (pay_compress ok).seq (setup_cost _ b p q)
  have v := Fixed.var (F:=F) (X:=Work F × Desk F)
  have l := Fixed.var (F:=F) (X:=(Work F × Desk F) × ℕ)
  have k := l.fst.fst.snd.get l.snd
  have r := (Fixed.num (F:=F) (X:=Work F × Desk F) 0).pair (Fixed.lit (0:F))
  have m := (y.pair t).seq (v.fst.fst.fst.fst.payTab ((Fixed.bit false).pair r)
    (k.neg.pair ((Fixed.num 0).pair (Fixed.lit 0))) _ b p)
  have e := (y.pair t).seq (v.fst.fst.fst.fst.payTab (.num 0)
    (k.branch (l.fst.snd.snd.fst.get l.snd) (.num 0)) _ b p)
  exact m.pair (e.pair w.snd.snd)

def draft (x : Front.Data F) (f : Mem Bool) : Draft F :=
  (compress x f,main x f,Rake.choose (compress x f) (main x f))

theorem pay_draft : Paid F s (fun i => draft (s i).1 (s i).2) T := by
  have b : Budget T := fun i => (ok i).one
  have p := fun i => (ok i).total
  have q := fun i => (ok i).black
  have y := (pay_compress ok).pair (pay_main s b p q)
  exact y.fst.pair (y.snd.pair (y.seq (pay_choose _ b p)))


end NR15.Islet
