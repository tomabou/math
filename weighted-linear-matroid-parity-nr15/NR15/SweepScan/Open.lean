import NR15.SweepScan.Surface

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

abbrev Draft (F : Type) := Front.Data F × ℕ × Mem ℕ

theorem pay_open (s : ι → Draft F) (b : Budget T)
    (q : ∀ i, ((s i).1.1.1:ℝ)+1 ≤ T i)
    (l : ∀ i, ((s i).1.1.2:ℝ) ≤ T i) :
    Paid F s (fun i => box (s i).1 (s i).2.1 (s i).2.2 (setup (s i).1) (start (s i).1)) T := by
  have p (i) : ((s i).1.1.1:ℝ) ≤ T i := by linarith [q i]
  have v := Fixed.var (F:=F) (X:=Draft F)
  have j := Fixed.var (F:=F) (X:=Draft F × ℕ)
  have k := fix_keep j.fst.fst j.fst.snd.snd j.snd
  have e : Paid F s (fun i => keep (s i).1 (s i).2.2) T := by
    apply (v.fst.fst.fst.paint (Fixed.bit true).empty k s b p).congr
    intro i
    funext t
    by_cases h : t < (s i).1.1.1 <;> simp [paint_apply,h,keep,Scan.repr]
  have y := (v.paid s b)
  have f := (e.pair y.fst.fst.fst).seq (Jump.pay Fixed.left Fixed.right b q)
  have t := y.fst.seq (setup_cost _ b p l)
  have d := (y.fst.pair (y.snd.snd.pair t)).seq (pay_down _ b p)
  have r := (y.fst.pair y.snd.snd).seq (pay_options _ b p l)
  have l := (Fixed.num (F:=F) 0).paid s b
  exact (y.fst.pair (y.snd.fst.pair (y.snd.snd.pair (r.pair f.fst)))).pair
    (d.pair (l.pair (l.pair f.snd)))


end NR15.Rake
