import GeneralMatching.Alarm.Resume

/-! 原辺一件から優先度を作り、所属または根または原辺の表を更新する。 -/
namespace GM.Alarm.P
open WM WM.Machine WM.Machine.Code Search Owner GM.Priority
noncomputable section

def reading : Code ℝ (fun x : ℕ × Atlas × Cards × ℕ =>
    Alarm.reading x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let i := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).seq Owner.P.owner
  let p := (arg.fst.pair (arg.snd.snd.fst.pair i)).seq label
  arg.snd.snd.snd.pair (i.pair ((p.fst.unary .present).unary .negB))

def observe : Code ℝ (fun x : Engine × Triple => Alarm.observe x.1 x.2) :=
  let n := arg.fst.fst.fst
  let t := arg.fst.snd.fst.fst
  let h := arg.fst.snd.snd.fst
  let a := arg.fst.snd.snd.snd
  let l := arg.snd.fst
  let r := arg.snd.snd.fst
  let x := (n.pair (t.pair (h.pair l))).seq reading
  let y := (n.pair (t.pair (h.pair r))).seq reading
  let vl := (n.pair (a.pair l)).seq Trie.P.price
  let vr := (n.pair (a.pair r)).seq Trie.P.price
  ((arg.snd.snd.snd.binary vl .minus).binary vr .minus).pair (x.pair y)

def inspect : Code ℝ (fun x : Engine × ℕ => Alarm.inspect x.1 x.2) :=
  let load := (arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd)).seq Search.P.load
  (arg.fst.pair load).seq observe

abbrev Propose := (ℕ × Tags × Cards) × Pool × ℕ × Sheet

def proposal : Code ℝ (fun x : Propose =>
    Alarm.proposal x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let b := arg.snd.snd.snd
  let book := arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.pair b))
  let m := (book.pair (arg.snd.fst.snd.snd.pair arg.snd.snd.fst)).seq replace
  b.pair (arg.snd.fst.snd.fst.pair m)

def bid : Code ℝ (fun x : Engine × Pool × Tip × Bid =>
    Alarm.bid x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let n := arg.fst.fst.fst
  let job := n.pair (arg.fst.snd.fst.snd.pair arg.fst.snd.snd.fst)
  let v := arg.snd.snd.fst
  let a := n.pair (arg.fst.snd.fst.fst.pair
    (arg.snd.fst.fst.pair (v.fst.pair arg.snd.snd.snd)))
  (job.pair (arg.snd.fst.pair (v.snd.fst.pair (a.seq Priority.P.revise)))).seq proposal

def half : Code ℝ (fun x : ℝ => x/2) :=
  (arg.binary ((atom .one).binary (atom .one) .plus) (.quotient div_zero)).castFun
    (fun _ => by rw [one_add_one_eq_two])

def lock : Code ℝ (fun x : ℕ × Pool × ℕ × ℝ => Alarm.lock x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let e := arg.snd.snd.fst
  let p := arg.snd.fst
  let w := ((arg.snd.snd.snd.seq half).pair e.inr).unary .some
  let q := (arg.fst.pair (p.snd.fst.pair (e.pair w))).seq Priority.P.put
  p.fst.pair (q.pair p.snd.snd)

theorem reading_time (n : ℕ) (t : Atlas) (h : Cards) (v : ℕ) :
    reading.time (n,t,h,v) ≤ 510*square n := by
  have := Owner.P.owner_time n t v
  have := label_time n h (owner n t v)
  have := square_le n
  unfold reading square; scalar_time; unfold square at *; omega

theorem observe_time (env : Engine) (w : Triple) : observe.time (env,w) ≤ 1550*square env.1.1 := by
  have := reading_time env.1.1 env.2.1.1 env.2.2.1 w.1
  have := reading_time env.1.1 env.2.1.1 env.2.2.1 w.2.1
  have := Trie.P.price_time (W:=ℝ) env.1.1 env.2.2.2 w.1
  have := Trie.P.price_time (W:=ℝ) env.1.1 env.2.2.2 w.2.1
  have := square_le env.1.1
  unfold observe; scalar_time; omega

theorem inspect_time (env : Engine) (e : ℕ) : inspect.time (env,e) ≤ 1720*square env.1.1 := by
  have := Search.P.load_time env.1.1 env.1.2 e
  have := observe_time env (Search.load env.1.1 env.1.2 e)
  have := square_le env.1.1
  unfold inspect; scalar_time; omega

theorem proposal_time (n : ℕ) (t : Tags) (h : Cards) (p : Pool) (i : ℕ) (b : Sheet) :
    proposal.time ((n,t,h),p,i,b) ≤ 872*n+630 := by
  have := replace_time n t h b p.2.2 i
  unfold proposal; scalar_time; omega

theorem bid_time (env : Engine) (p : Pool) (x : Tip) (c : Bid) :
    bid.time (env,p,x,c) ≤ 2900*square env.1.1 := by
  have := Priority.P.revise_time env.1.1 env.2.1.1 p.1 x.1 c
  have := proposal_time env.1.1 env.2.1.2 env.2.2.1 p x.2.1 (revise env.1.1 env.2.1.1 p.1 x.1 c)
  have := square_le env.1.1
  unfold bid; scalar_time; omega

theorem half_time (u : ℝ) : half.time u ≤ 10 := by
  unfold half; rw [time_castFun]; scalar_time; omega

theorem lock_time (n : ℕ) (p : Pool) (e : ℕ) (w : ℝ) :
    lock.time (n,p,e,w) ≤ 268*n+150 := by
  have := half_time w
  have := Priority.P.put_time n e p.2.1 (some (w/2,.inr e))
  unfold lock; scalar_time; omega

end
end GM.Alarm.P

