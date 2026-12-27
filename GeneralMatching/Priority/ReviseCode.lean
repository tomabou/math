import GeneralMatching.Priority.QueueCode

/-! 一件の予約訂正。反復回数と各反復での表操作を両方数える。 -/
namespace GM.Priority.P
open WM WM.Machine WM.Machine.Code Search Owner
noncomputable section

abbrev Job := ℕ × Atlas × Sheet × ℕ × Option Bid

def fixOne : Code ℝ (fun x : (ℕ × Atlas) × Sheet × Change =>
    Priority.fixOne x.1.1 x.1.2 x.2.1 x.2.2) :=
  let v := arg.snd.snd.fst
  let w := (arg.fst.fst.pair arg.snd).seq write
  let h := (arg.fst.fst.pair (arg.fst.snd.pair v)).seq Owner.P.pin
  let o := (arg.fst.fst.pair (w.pair v)).seq low
  w.pair (caseOpt h.snd (atom .none)
    ((arg.snd.pair ((arg.fst.seq v).pair (arg.fst.seq o))).unary .some))

def fixStep : Code ℝ (fun x : Job × Work => Priority.fixStep x.1.1 x.1.2.1 x.2) :=
  let a := arg.fst.fst.pair arg.fst.snd.fst
  caseOpt arg.snd.snd arg.snd
    (((arg.fst.seq a).pair (arg.fst.snd.fst.pair arg.snd)).seq fixOne)

def fixAll : Code ℝ (fun x : Job => Priority.fixAll x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let seed := arg.snd.snd.fst.pair
    ((arg.snd.snd.snd.fst.pair arg.snd.snd.snd).unary .some)
  (times (arg.fst.binary (atom .oneI) .plusI) seed fixStep).fst

def revise : Code ℝ (fun x : ℕ × Atlas × Sheet × ℕ × Bid =>
    Priority.revise x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let v := arg.snd.snd.snd.fst
  let b := arg.snd.snd.fst
  let a := (arg.fst.pair (b.pair (v.pair v))).seq entry
  let d := (a.pair (arg.snd.snd.snd.snd.unary .some)).seq best
  (arg.fst.pair (arg.snd.fst.pair (b.pair (v.pair d)))).seq fixAll

theorem fixOne_time (n : ℕ) (t : Atlas) (b : Sheet) (c : Change) :
    fixOne.time ((n,t),b,c) ≤ 1602*n+790 := by
  have := Owner.P.pin_time n t c.1
  have := write_time n b c.1 c.2.1 c.2.2
  have := low_time n (Priority.write n b c.1 c.2.1 c.2.2) c.1
  obtain ⟨v,u,x⟩ := c
  dsimp only at *
  unfold fixOne; scalar_time
  cases (pin n t v).2 <;> simp only [Option.elim] <;> omega

theorem fixStep_time (x : Job) (w : Work) :
    fixStep.time (x,w) ≤ 1602*x.1+870 := by
  unfold fixStep; scalar_time
  cases w.2 with
  | none => simp only [Option.elim]; omega
  | some c =>
    have := fixOne_time x.1 x.2.1 w.1 c
    simp only [Option.elim]; omega

theorem fixAll_time (n : ℕ) (t : Atlas) (b : Sheet) (v : ℕ) (o : Option Bid) :
    fixAll.time (n,t,b,v,o) ≤ 1610*square n := by
  unfold fixAll fst; rw [time_seq]
  have a := times_le (W:=ℝ) (Γ:=Job) (arg.fst.binary (atom .oneI) .plusI)
    (arg.snd.snd.fst.pair ((arg.snd.snd.snd.fst.pair arg.snd.snd.snd).unary .some)) fixStep
    (n,t,b,v,o) (1602*n+870) (fixStep_time _)
  simp only [binary,snd,fst,arg,time_seq,time_pair,unary,time_atom,Op.steps,square] at *
  ring_nf at *
  omega

theorem revise_time (n : ℕ) (t : Atlas) (b : Sheet) (v : ℕ) (d : Bid) :
    revise.time (n,t,b,v,d) ≤ 2000*square n := by
  have := entry_time n b v v
  have := best_time (Priority.entry n b v v) (some d)
  have := fixAll_time n t b v (Priority.best (Priority.entry n b v v) (some d))
  have := square_le n
  unfold revise; scalar_time; omega

end
end GM.Priority.P

