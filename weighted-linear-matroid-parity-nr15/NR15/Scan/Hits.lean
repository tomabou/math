import NR15.Scan.Colors

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X Y : Type}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

abbrev Order (F : Type) := Issue F × Ids

theorem pay_hits (z : ι → Order F) (b : Budget T) (l : ∀ i, ((z i).2.1:ℝ) ≤ T i) :
    Paid F z (fun i => sparse (z i).2 (unpack (z i).1)) T := by
  have k := Fixed.var (F:=F) (X:=Order F)
  have u := Fixed.var (F:=F) (X:=(Order F × ℕ) × ℕ)
  have c := u.fst.fst.fst
  have j := u.fst.snd
  have y := u.snd
  have g := (fix_hit c j).branch ((fix_hit c y).branch
    (.by_test ((fix_priority c y).le (fix_priority c j)) j y) j) y
  have a := Fixed.var (F:=F) (X:=(Order F × ℕ) × Mem ℕ)
  have x := a.fst.fst.fst
  have p := a.fst.snd
  have t := (fix_hit x p).branch
    (a.snd.put (fix_old x p).fst.fst (p.inc (.num 1))) a.snd
  have v := (fix_signal x p).isZero.neg.branch
    (a.snd.put (x.snd.fst.fst.snd.fst.get p) (p.inc (.num 1))) a.snd
  exact (pay_run k.snd (.num 0) g b l).pair ((pay_run k.snd (Fixed.num 0).empty t b l).pair
    (pay_run k.snd (Fixed.num 0).empty v b l))


end NR15.Scan
