import NR15.Spindle.Entry

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}


theorem pay_init (s : ι → Draft F) (e : ι → Desk F) (b : Budget T)
    (q : ∀ i, ((s i).1.1.1:ℝ)+1 ≤ T i) (l : ∀ i, ((s i).1.1.2:ℝ) ≤ T i) :
    Paid F (fun i => (s i,e i))
      (fun i => box (s i).1 (s i).2.1 (s i).2.2 (e i) (init (s i).1 (s i).2.2 (e i))) T := by
  let a := fun i => (s i,e i)
  have p (i) : ((s i).1.1.1:ℝ) ≤ T i := by linarith [q i]
  have v := Fixed.var (F:=F) (X:=Draft F × Desk F)
  have j := Fixed.var (F:=F) (X:=(Draft F × Desk F) × ℕ)
  have k := fix_keep j.fst.fst.fst j.fst.fst.snd.snd j.snd
  have m : Paid F a (fun i => keep (s i).1 (s i).2.2) T := by
    apply (v.fst.fst.fst.fst.paint (Fixed.bit true).empty k a b p).congr
    intro i
    funext t
    by_cases h : t < (s i).1.1.1 <;> simp [a,paint_apply,h,keep,Scan.repr]
  have t : Paid F a (fun i => remaining (keep (s i).1 (s i).2.2) (e i)) T := by
    apply (v.fst.fst.fst.fst.paint (Fixed.bit true).empty
      (k.either (j.fst.snd.fst.get j.snd).fst.neg) a b p).congr
    intro i
    funext t
    by_cases h : t < (s i).1.1.1 <;> simp [a,remaining,paint_apply,h,keep,Scan.repr]
  have y := (v.fst.paid a b)
  have f := (m.pair y.fst.fst.fst).seq (Jump.pay Fixed.left Fixed.right b q)
  have u := (t.pair y.fst.fst.fst).seq (Jump.pay Fixed.left Fixed.right b q)
  have d := (y.fst.pair (y.snd.snd.pair (v.snd.paid a b))).seq (pay_down _ b p)
  have r := (y.fst.pair y.snd.snd).seq (pay_options _ b p l)
  have l := (Fixed.num (F:=F) 0).paid a b
  exact (y.fst.pair (y.snd.fst.pair (y.snd.snd.pair (r.pair f.fst)))).pair
    (d.pair (l.pair (l.pair u.fst)))


end NR15.Rake
