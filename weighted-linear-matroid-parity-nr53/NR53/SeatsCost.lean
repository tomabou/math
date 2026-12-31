import NR53.SeatsCount

/-! Stable sorting by bounded integer keys and constructing both address maps cost linear time in the number of objects plus the key range. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested.Seats
open Finset
variable {n m i j k r t : ℕ} {f : Mem ℕ}
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}

abbrev Query := (ℕ × ℕ) × Mem ℕ

theorem paid (x : ι → Query) (b : Budget T) (u : ∀ i, ((x i).1.1:ℝ) ≤ T i)
    (w : ∀ i, (((x i).1.2+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => arrange (x i).1.1 (x i).1.2 (x i).2) T := by
  have a := Fixed.var (X:=Query) (F:=F)
  have v := Fixed.var (X:=(Query × ℕ) × Pair) (F:=F)
  have k := v.fst.fst.snd.get v.fst.snd
  have e := v.snd.fst.get k
  have c : Paid F x (fun i => counts (x i).2 (x i).1.1) T :=
    a.fst.fst.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
      ((v.snd.fst.put k (e.inc (Fixed.num 1))).pair (v.snd.snd.put v.fst.snd e)) _ b u
  have d := Fixed.var (X:=ℕ × Mem ℕ) (F:=F)
  have y := Fixed.var (X:=((ℕ × Mem ℕ) × ℕ) × Ids) (F:=F)
  have l := (((a.fst.snd.inc (Fixed.num 1)).paid x b).pair c.fst).seq
    (d.fst.payScan ((Fixed.num 0).pair (Fixed.num 0).empty)
      ((y.snd.fst.inc (y.fst.fst.snd.get y.fst.snd)).pair (y.snd.snd.put y.fst.snd y.snd.fst))
      _ b w)
  have h := Fixed.var (X:=Ids × Pair) (F:=F)
  have j := Fixed.var (X:=(Ids × Pair) × ℕ) (F:=F)
  have p := ((a.paid x b).fst.fst.pair (a.paid x b).snd).pair (l.snd.pair c.snd)
  have q := p.seq (h.fst.fst.payTab (.num 0)
    ((j.fst.snd.fst.get (j.fst.fst.snd.get j.snd)).inc (j.fst.snd.snd.get j.snd)) _ b u)
  have g := Fixed.var (X:=(ℕ × Mem ℕ) × ℕ) (F:=F)
  have z := (((a.paid x b).fst.fst).pair q).seq
    (d.fst.bucket (g.fst.snd.get g.snd) (.bit true) _ b u)
  exact (((a.paid x b).fst.snd.pair l.snd).thenFixed (d.snd.get d.fst) b).pair (q.pair z)

end NR53.Nested.Seats
