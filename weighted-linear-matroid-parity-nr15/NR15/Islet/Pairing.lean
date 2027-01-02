import NR15.Islet.Erase

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
open NR15.Rake


abbrev Edition (F : Type) := (Mem Bool × ℕ) × Desk F × Desk F

theorem pay_merge (s : ι → Edition F) (b : Budget T) (p : ∀ i, ((s i).1.2:ℝ) ≤ T i) :
    Paid F s (fun i => merge (s i).1.1 (s i).1.2 (s i).2.1 (s i).2.2) T := by
  have v := Fixed.var (F:=F) (X:=Edition F)
  have t := Fixed.var (F:=F) (X:=Edition F × ℕ)
  have e := t.fst.fst.fst.get t.snd
  have u := t.fst.snd.fst
  have w := t.fst.snd.snd
  have k := v.fst.snd
  have m := k.paint v.snd.fst.fst (e.branch (w.fst.get t.snd) (u.fst.get t.snd)) s b p
  have l := k.paint v.snd.fst.snd.fst (e.branch (w.snd.fst.get t.snd) (u.snd.fst.get t.snd)) s b p
  have r := k.paint v.snd.fst.snd.snd (e.branch (w.snd.snd.get t.snd) (u.snd.snd.get t.snd)) s b p
  exact m.pair (l.pair r)


end NR15.Islet
