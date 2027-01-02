import NR15.Islet.Remainder

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
open NR15.Rake


open Nested.Seats

theorem pay_counts (s : ι → Mem ℕ × ℕ) (b : Budget T) (p : ∀ i, ((s i).2:ℝ) ≤ T i) :
    Paid F s (fun i => (counts (s i).1 (s i).2).1) T := by
  have a := Fixed.var (X:=Mem ℕ × ℕ) (F:=F)
  have v := Fixed.var (X:=((Mem ℕ × ℕ) × ℕ) × Nested.Seats.Pair) (F:=F)
  have k := v.fst.fst.fst.get v.fst.snd
  have e := v.snd.fst.get k
  exact (a.snd.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
    ((v.snd.fst.put k (e.inc (Fixed.num 1))).pair (v.snd.snd.put v.fst.snd e)) s b p).fst

abbrev Work (F : Type) := Front.Data F × Mem Bool

theorem pay_names (s : ι → Work F × ℕ) (b : Budget T) (p : ∀ i, ((s i).1.1.1.1:ℝ) ≤ T i) :
    Paid F s (fun i => names (s i).1.1 (s i).1.2 (s i).2) T := by
  have a := Fixed.var (X:=Work F × ℕ) (F:=F)
  have v := Fixed.var (X:=(Work F × ℕ) × ℕ) (F:=F)
  exact a.fst.fst.fst.fst.payTab (.num 0)
    ((v.fst.fst.snd.get v.snd).branch (v.fst.fst.fst.snd.fst.get v.snd) v.fst.snd) s b p

theorem pay_main (s : ι → Work F) (b : Budget T)
    (p : ∀ i, ((s i).1.1.1:ℝ) ≤ T i) (q : ∀ i, ((s i).1.1.2:ℝ) ≤ T i) :
    Paid F s (fun i => main (s i).1 (s i).2) T := by
  have t := Paid.input (a:=s) (F:=F) (T:=T)
  have f := (t.pair t.fst.fst.fst).seq (pay_names _ b p)
  have n := (f.pair t.fst.fst.fst).seq (pay_counts _ b p)
  have m := (f.pair t.fst.fst.snd).seq (pay_counts _ b q)
  let U := Front.Data F × Mem ℕ × Mem ℕ
  have u := Fixed.var (X:=U) (F:=F)
  have v := Fixed.var (X:=U × ℕ) (F:=F)
  have k := v.fst.fst.snd.fst.get v.snd
  have w := ((v.fst.snd.fst.get k).times v.fst.fst.fst.snd).inc
    ((v.fst.snd.snd.get k).times v.fst.fst.fst.fst)
  have r := (t.fst.pair (n.pair m)).seq (u.fst.fst.fst.argmax (.bit true) w.asInt _ b p)
  exact (t.fst.snd.fst.pair r).seq ((Fixed.left.get Fixed.right).paid _ b)


end NR15.Islet
