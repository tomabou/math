import NR15.SweepScan.Engine

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

abbrev Page (F : Type) := Front.Data F × Mem ℕ × Desk F

theorem pay_down (z : ι → Page F) (b : Budget T) (p : ∀ i, ((z i).1.1.1:ℝ) ≤ T i) :
    Paid F z (fun i => down (z i).1 (z i).2.1 (z i).2.2) T := by
  have v := Fixed.var (F:=F) (X:=Page F)
  have j := Fixed.var (F:=F) (X:=Page F × ℕ)
  have k := fix_keep j.fst.fst j.fst.snd.fst j.snd
  have u := j.fst.snd.snd.snd
  have l := v.fst.fst.fst.paint v.snd.snd.snd.fst
    (k.branch (u.fst.get j.snd) (.num 0)) z b p
  have r := v.fst.fst.fst.paint v.snd.snd.snd.snd
    (k.branch (u.snd.get j.snd) (zero_cost (.num 0))) z b p
  apply ((v.snd.snd.fst.paid _ b).pair (l.pair r)).congr
  intro i
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext j <;>
    by_cases e : j < (z i).1.1.1 <;> simp [down,paint_apply,keep,Scan.repr,e]

theorem pay_up (z : ι → Page F) (b : Budget T) (p : ∀ i, ((z i).1.1.1:ℝ) ≤ T i) :
    Paid F z (fun i => up (z i).1 (z i).2.1 (z i).2.2) T := by
  have v := Fixed.var (F:=F) (X:=Page F)
  have j := Fixed.var (F:=F) (X:=Page F × ℕ)
  have k := j.fst.snd.fst.get j.snd
  have u := j.fst.snd.snd.snd
  have l := v.fst.fst.fst.paint v.snd.snd.snd.fst (u.fst.get k) z b p
  have r := v.fst.fst.fst.paint v.snd.snd.snd.snd (u.snd.get k) z b p
  apply ((v.snd.snd.fst.paid _ b).pair (l.pair r)).congr
  intro i
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext j <;>
    by_cases e : j < (z i).1.1.1 <;> simp [up,paint_apply,Scan.repr,e]


end NR15.Rake
