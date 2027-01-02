import NR15.SweepScan.Reduction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

abbrev Pick (F : Type) := Front.Data F × ℕ

theorem fix_inside {X : Type} {a : X → Front.Data F} {h i : X → ℕ}
    (x : Fixed F a) (u : Fixed F h) (v : Fixed F i) :
    Fixed F (fun z => inside (a z) (h z) (i z)) :=
  ((x.snd.fst.get v).eq u).both (v.eq u).neg

theorem pay_sample (s : ι → Pick F)
    (b : Budget T) (p : ∀ i, ((s i).1.1.1:ℝ) ≤ T i) (c : Bool) :
    Paid F s (fun i => sample (s i).1 (s i).2 c) T := by
  have a := Fixed.var (X:=Pick F) (F:=F)
  have v := Fixed.var (X:=Pick F × ℕ) (F:=F)
  have l := v.snd.lt v.fst.fst.fst.snd
  have q : Fixed F (fun z : Pick F × ℕ => tone z.1.1 z.2 == c) :=
    (l.xor (.bit c)).neg.congr (by intro z; unfold tone; cases (decide (z.2 < z.1.1.1.2)) <;> cases c <;> rfl)
  exact a.fst.fst.fst.argmax ((fix_inside v.fst.fst v.fst.snd v.snd).both q) (.int 0) _ b p

theorem pay_choose (s : ι → Pick F)
    (b : Budget T) (p : ∀ i, ((s i).1.1.1:ℝ) ≤ T i) :
    Paid F s (fun i => choose (s i).1 (s i).2) T := by
  have a := Fixed.var (X:=Pick F × ℕ × ℕ) (F:=F)
  have v := Fixed.var (X:=(Pick F × ℕ × ℕ) × ℕ) (F:=F)
  have l := v.snd.lt v.fst.fst.fst.fst.snd
  have q := (fix_inside v.fst.fst.fst v.fst.fst.snd v.snd).branch
    (l.branch v.fst.snd.fst v.fst.snd.snd) v.snd
  have f := (Paid.input.pair ((pay_sample s b p true).pair (pay_sample s b p false)))
  apply (f.seq (a.fst.fst.fst.fst.paint (Fixed.num 0).empty q _ b p)).congr
  intro i
  funext j
  rw [paint_apply,choose]
  by_cases g : j < (s i).1.1.1
  · by_cases w : j < (s i).1.1.2 <;> simp [tone,g,w]
  simp [g]


end NR15.Rake
