import NR53.RestartSorted

/-! Charge the four scatter passes, the coordinate union, and stable compaction by the original axis and label counts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {σ : ℝ}
variable {U : ι → ℝ}

structure Room (v : ι → Labels) (T : ι → ℝ) : Prop where
  budget : Budget T
  n : ∀ i, ((v i).size:ℝ) ≤ T i
  p : ∀ i, ((v i).pairs:ℝ) ≤ T i
  r : ∀ i, ((v i).rows:ℝ) ≤ T i

theorem pay_tags (v : ι → Labels) (b : Room v U) :
    Paid F v (fun i => (v i).tags) U := by
  have z := Fixed.var (F:=F) (X:=Labels)
  have x := Fixed.var (F:=F) (X:=Labels × ℕ)
  have p := z.fst.snd.fst
  have r := z.fst.snd.snd
  have t := (Fixed.bit (F:=F) (X:=Labels) true).empty
  have a := (((z.snd.fst.fst.pair t).pair p).paid v b.budget).seq
    (paid_scatter _ _ _ b.budget b.p)
  have j := x.fst.snd.fst
  have g := p.payTab (.num 0) (j.snd.fst.get (j.fst.get x.snd)) v b.budget b.p
  have c := ((g.pair (t.paid v b.budget)).pair (p.paid v b.budget)).seq
    (paid_scatter _ _ _ b.budget b.p)
  have l := z.snd.snd.snd
  have d := (((z.snd.fst.snd.snd.pair l).pair r).paid v b.budget).seq
    (paid_scatter _ _ _ b.budget b.r)
  have h := r.payTab (.num 0) (x.fst.snd.snd.fst.get (j.snd.snd.get x.snd)) v b.budget b.r
  have e := ((h.pair (l.paid v b.budget)).pair (r.paid v b.budget)).seq
    (paid_scatter _ _ _ b.budget b.r)
  exact a.pair (c.pair (d.pair e))

theorem pay_include (v : ι → Labels) (b : Room v U) :
    Paid F v (fun i => (v i).includeAt) U := by
  have z := Fixed.var (F:=F) (X:=Labels)
  have t := Fixed.var (F:=F) (X:=ℕ × Tags)
  have x := Fixed.var (F:=F) (X:=(ℕ × Tags) × ℕ)
  have j := x.fst.snd
  have y := ((j.fst.get x.snd).either (j.snd.fst.get x.snd)).either (j.snd.snd.fst.get x.snd)
  exact ((z.fst.fst.paid v b.budget).pair (pay_tags v b)).seq
    (t.fst.payTab (.bit false) (y.either (j.snd.snd.snd.get x.snd)) _ b.budget b.n)

theorem pay_ids (v : ι → Labels × Mem Bool) (b : Room (fun i => (v i).1) U) :
    Paid F v (fun i => (v i).1.ids (v i).2) U := by
  have t := Paid.input (F:=F) (a:=v) (T:=U)
  exact (t.fst.fst.fst.pair ((t.fst.seq (pay_include _ b)).pair t.snd)).seq
    (pay_sort _ b.budget b.n)

end NR53.Branched.Restart
