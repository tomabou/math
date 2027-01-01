import GeneralMatching.Alarm.CardCode

/-! 更新リストに対する根ごとの予約の計算と置換。 -/
namespace GM.Alarm.P
open WM WM.Machine WM.Machine.Code Search Owner GM.Priority
noncomputable section

abbrev Book := ℕ × Tags × Cards × Sheet
abbrev Edit := Book × Diary × ℕ

def fromBid : Code ℝ (fun x : Card × Option Bid => Alarm.fromBid x.1 x.2) :=
  caseOpt arg.snd (atom .none)
    (((arg.snd.fst.binary arg.fst.fst.snd.snd .minus).pair arg.snd.snd.inr).unary .some)

def ticket : Code ℝ (fun x : ℕ × Card × ℕ × Option Bid => Alarm.ticket x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let ha := (nat 2).binary arg.fst.snd.snd.fst .leI
  let w := (arg.fst.snd.fst.snd.fst.pair arg.fst.fst.inl).unary .some
  let f := (arg.fst.snd.fst.pair arg.fst.snd.snd.snd).seq fromBid
  caseOpt arg.snd.fst.fst (atom .none) (branch (arg.snd.fst.unary .present)
    (branch (arg.snd.snd.unary .present) (branch ha w (atom .none)) f) (atom .none))

def quote : Code ℝ (fun x : Book × ℕ =>
    Alarm.quote x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
  let a := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Owner.P.sizeAt
  let c := (arg.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd)).seq read
  let b := (arg.fst.fst.pair (arg.fst.snd.snd.snd.pair a.snd)).seq Priority.P.low
  (arg.snd.pair (c.pair (a.fst.pair b))).seq ticket

def replace : Code ℝ (fun x : Edit =>
    Alarm.replace x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2) :=
  let k := (arg.fst.pair arg.snd.snd).seq quote
  (arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair k))).seq Priority.P.put

def refresh : Code ℝ (fun x : Book × Diary × List ℕ =>
    Alarm.refresh x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq replace)

theorem fromBid_time (h : Card) (o : Option Bid) : fromBid.time (h,o) ≤ 45 := by
  unfold fromBid; scalar_time; cases o <;> simp only [Option.elim] <;> omega

theorem ticket_time (i : ℕ) (h : Card) (k : ℕ) (o : Option Bid) :
    ticket.time (i,h,k,o) ≤ 100 := by
  have := fromBid_time h o
  unfold ticket; scalar_time
  cases h.1 with
  | none => simp only [Option.elim]; omega
  | some c =>
    simp only [Option.elim,nat_time]; split
    · split
      · split <;> omega
      omega
    omega

theorem quote_time (n : ℕ) (t : Tags) (h : Cards) (b : Sheet) (i : ℕ) :
    quote.time ((n,t,h,b),i) ≤ 604*n+440 := by
  have := Owner.P.sizeAt_time n t i
  have := read_time n h i
  have := Priority.P.low_time n b (sizeAt n t i).2
  have := ticket_time i (Alarm.read n h i) (sizeAt n t i).1 (low n b (sizeAt n t i).2)
  unfold quote; scalar_time; omega

theorem replace_time (n : ℕ) (t : Tags) (h : Cards) (b : Sheet) (m : Diary) (i : ℕ) :
    replace.time ((n,t,h,b),m,i) ≤ 872*n+550 := by
  have := quote_time n t h b i
  have := Priority.P.put_time n i m (Alarm.quote n t h b i)
  unfold replace; scalar_time; omega

theorem refresh_time (n : ℕ) (t : Tags) (h : Cards) (b : Sheet) (m : Diary) (l : List ℕ) :
    refresh.time ((n,t,h,b),m,l) ≤ (872*n+590)*l.length+20 := by
  unfold refresh
  apply le_trans (scan_le _ _ _ _ (872*n+575) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _ d; have := replace_time n t h b d i; scalar_time; omega

end
end GM.Alarm.P

