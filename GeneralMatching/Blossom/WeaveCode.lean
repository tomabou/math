import GeneralMatching.Blossom.RingCode

/-! 展開後の子へのラベルの生成。 -/
namespace GM.Search.P
open WM WM.Machine WM.Machine.Code
noncomputable section


abbrev Spin := (Bool × Bool) × Port × Ports
abbrev Stitch := (ℕ × ℕ × ℕ) × Ports × Ports

def spool : Code ℝ (fun x : Spin × Loom × Port => Search.spool x.1.1.1 x.2.1 x.2.2) :=
  let live := arg.fst.fst.fst
  let even := arg.snd.fst.fst
  let v := arg.snd.fst.snd.fst
  let w := arg.snd.snd
  let tree := branch even ((v.snd.unary .some).pair (w.snd.unary .some))
    ((atom .none).pair (v.fst.unary .some))
  let far := ((branch even w.snd v.snd).unary .some).pair (atom .none)
  let t := (w.fst.pair (branch live tree far)).binary arg.snd.fst.snd.snd .cons
  (even.unary .negB).pair (w.pair t)

def roll : Code ℝ (fun x : Spin =>
    x.2.2.foldl (Search.spool x.1.1) (x.1.2,x.2.1,[])) :=
  scan arg.snd.snd (arg.fst.snd.pair (arg.snd.fst.pair (.atom .nil))) spool

def weave : Code ℝ (fun x : Spin => Search.weave x.1.1 x.1.2 x.2.1 x.2.2) := roll.snd.snd.rev

def strandLabels : Code ℝ (fun x : Stitch =>
    Search.strandLabels x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let z := atom (.flag true)
  let o := atom .zeroI
  let p := arg.snd.fst.append (arg.fst.snd.binary (atom .nil) .cons)
  let a := ((z.pair z).pair ((o.pair arg.fst.fst).pair p)).seq weave
  let b := (((atom (.flag false)).pair z).pair ((o.pair o).pair arg.snd.snd)).seq weave
  a.append b

def arrange (e b f i : ℕ) (l : Ports) :=
  let d := Search.side i b l
  Search.strandLabels e b f d.1 d.2

def plan : Code ℝ (fun x : (ℕ × ℕ × ℕ) × ℕ × Ports =>
    arrange x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let w := (arg.snd.fst.pair (arg.fst.snd.fst.pair arg.snd.snd)).seq side
  (arg.fst.pair w).seq strandLabels

theorem roll_time (x : Spin) : roll.time x ≤ 155*x.2.2.length+45 := by
  unfold roll
  apply le_trans (scan_le _ _ _ _ 130 ?_)
  · scalar_time; omega
  · intros; unfold spool; scalar_time; split_ifs <;> omega

theorem weave_length (a b : Bool) (v : Port) (p : Ports) :
    (Search.weave a b v p).length = p.length := by
  simpa using congrArg List.length (weave_keys a b v p)

theorem weave_time (x : Spin) : weave.time x ≤ 175*x.2.2.length+70 := by
  have h := weave_length x.1.1 x.1.2 x.2.1 x.2.2
  rw [Search.weave,List.length_reverse] at h
  have := roll_time x
  unfold weave
  apply le_trans (rev_le _ _)
  scalar_time; rw [h]; omega

theorem strandLabels_time (e b f : ℕ) (p q : Ports) :
    strandLabels.time ((e,b,f),p,q) ≤ 300*(p.length+q.length)+500 := by
  have a := weave_time ((true,true),(0,e),p++[(b,f)])
  have d := weave_time ((false,true),(0,0),q)
  have h := append_le (W:=ℝ) arg.snd.fst (arg.fst.snd.binary (atom .nil) .cons) ((e,b,f),p,q)
  unfold strandLabels
  apply le_trans (append_le _ _ _)
  scalar_time
  simp only [snd,fst,arg,binary,time_seq,time_pair,time_atom,Op.steps,weave_length,List.length_append,
    List.length_cons,List.length_nil] at a d h ⊢
  omega

theorem plan_time (e b f i : ℕ) (l : Ports) :
    plan.time ((e,b,f),i,l) ≤ 620*l.length+820 := by
  have a := side_time i b l
  have q := side_bound i b l
  have := strandLabels_time e b f (Search.side i b l).1 (Search.side i b l).2
  unfold plan; scalar_time
  simp only [Prod.mk.eta] at *
  omega

end
end GM.Search.P

