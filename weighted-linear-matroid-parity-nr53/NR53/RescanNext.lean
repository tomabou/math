import NR53.RescanState

/-! The output of one decoded call is passed directly to the compressed exchange. The next stage retains the same prices, scale and unit cap. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}

section
variable (q : Open a A w L s) (v : Decoder k δ d)

include q v

theorem Open.tie :
    Tight A w L (selected a s) (live a s) (selected a (update d a s)) (live a (update d a s)) :=
  (q.report v).2.2.1

theorem Open.feed :
    Restart.Resumable (book d a s) ∧
      Restart.Works A w L (selected a (update d a s)) (live a (update d a s))
        (update d a s).1 s.2.1.1 (update d a s).2 := by
  have mask : Masks (update d a s).1 (selected a (update d a s)) (live a (update d a s)) :=
    ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩
  exact Restart.resumes q.full q.ordered mask (q.tie v)

theorem Open.next :
    Current a A w L (update d a s) ∧ height (update d a s) ≤ height s ∧ width (update d a s) ≤ width s := by
  obtain ⟨_,b,g,r,l⟩ := q.feed v
  have m := q.tie v
  have z : Rounds.Summed (update d a s).2.1.1 :=
    Rounds.summed_after (Restart.rejoin (Restart.along (book d a s)))
  exact ⟨⟨q.valid.exchange m,b,g,z,(Nat.mul_le_mul_left 5 r).trans q.rows,
    (card_le_card m.sub).trans q.entry⟩,r,l⟩

theorem Open.returned :
    (answer d a s).1.1 = invoke k (call a s) :=
  (q.report v).1.trans (of_short (k:=k) (x:=call a s) rfl).1

theorem Open.volume :
    (live a (update d a s)).card + 2*(call a s).1.profit (invoke k (call a s)) =
      (live a s).card := by
  rw [← q.returned v]
  exact (q.report v).2.2.2.1

theorem Open.remaining :
    Interval.left k (call a s) = (live a (update d a s)).card := by
  have n : Interval.left k (call a s) + 2*(call a s).1.profit (invoke k (call a s)) =
      (call a s).1.s := by
    rw [Interval.left,← q.returned v]
    exact (q.report v).2.1.volume
  rw [q.start] at n
  have := q.volume v
  omega

end

/-! The code representation supplied to the reader and to the exchange contains no semantic witnesses, index sets or cost counters. -/
abbrev Data (F : Type) := Settings × State F

def Usable (d : Reader F) (a : Settings) (s : State F) :=
  Admissible (query a s) ∧ Restart.Resumable (book d a s) ∧ runsReady s.2.1.1

theorem Open.usable (q : Open a A w L s) (v : Decoder k δ d) :
    Usable d a s :=
  ⟨⟨h,A,w,L,q.fits⟩,(q.feed v).1,q.full.reader_ready q.sums⟩

theorem fixed_query : Fixed F (fun z : Data F => query z.1 z.2) := by
  have v := Fixed.var (F:=F) (X:=Data F)
  have m := v.snd.snd
  exact (m.fst.fst.pair m.snd).pair (v.fst.fst.pair (v.snd.fst.pair
    (v.fst.snd.fst.fst.pair (v.fst.snd.fst.snd.pair (.bit false)))))

end NR53.Branched.Rescan
