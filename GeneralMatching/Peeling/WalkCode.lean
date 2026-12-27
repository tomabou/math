import GeneralMatching.Peeling.BoardCode

/-! 閉路列挙の各ステップは定数回の表操作と単一セルへの記録からなる。 -/
namespace GM.Peel.P
open WM WM.Machine WM.Machine.Code
noncomputable section


def beginRing : Code ℝ (fun x : ℕ × Board × List Ports × Item =>
    Peel.beginRing x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let p := arg.snd.snd.snd
  let s := (arg.fst.pair (arg.snd.fst.pair p)).seq (edit false)
  let l := (p.snd.snd.pair p.fst).binary (atom .nil) .cons
  let t := (p.snd.fst.pair (p.snd.snd.pair ((atom (.flag false)).pair l))).unary .some
  (s.pair (arg.snd.snd.fst.pair t)).unary .some

def attach : Code ℝ (fun x : ℕ × Board × List Ports × Trace × Item =>
    Peel.attach x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let t := arg.snd.snd.snd.fst
  let q := arg.snd.snd.fst
  let p := arg.snd.snd.snd.snd
  let v := (p.pair t.snd.fst).seq other
  let w := (arg.fst.pair (arg.snd.fst.pair p)).seq (edit false)
  let l := (v.pair p.fst).binary t.snd.snd.snd .cons
  let close := (w.pair ((l.binary q .cons).pair (atom .none))).unary .some
  let u := (t.fst.pair (v.pair ((t.snd.snd.fst.unary .negB).pair l))).unary .some
  branch (v.binary t.fst .eqI) (branch t.snd.snd.fst close (atom .none))
    ((w.pair (q.pair u)).unary .some)

def follow : Code ℝ (fun x : ℕ × Board × List Ports × Trace =>
    Peel.follow x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let t := arg.snd.snd.snd
  let idx := ((arg.fst.pair (arg.snd.fst.fst.pair t.snd.fst)).seq Near.Peel.P.read).snd
  let p := (arg.fst.pair (arg.snd.fst.pair idx)).seq entry
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (t.pair p)))).seq attach

def move : Code ℝ (fun x : ℕ × State => Peel.move x.1 x.2) :=
  caseOpt arg.snd.snd.snd
    (caseOpt (arg.snd.fst.snd.seq Trie.P.summary) (arg.snd.unary .some)
      ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq beginRing))
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq follow)

def tick : Code ℝ (fun x : ℕ × Progress => Peel.tick x.1 x.2) :=
  caseOpt arg.snd (atom .none) ((arg.fst.fst.pair arg.snd).seq move)

def walk : Code ℝ (fun x : ℕ × Board × List Item => Peel.walk x.1 x.2.1 x.2.2) :=
  scan arg.snd.snd ((arg.snd.fst.pair ((atom .nil).pair (.atom .none))).unary .some)
    ((arg.fst.fst.pair arg.snd.fst).seq tick)

def bounded : Code ℝ (fun x : ℕ × Board × ℕ => Peel.bounded x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Near.Peel.P.read).fst.binary
    (nat 2) .leI

def ok : Code ℝ (fun x : ℕ × Board × List Item => Peel.ok x.1 x.2.1 x.2.2) :=
  checkAll arg.snd.snd (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.fst)).seq bounded).binary
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.snd)).seq bounded) .andB)

def outcome : Code ℝ Peel.outcome :=
  caseOpt arg (atom .none) (arg.snd.snd.fst.unary .some)

theorem beginRing_time (n : ℕ) (s : Board) (q : List Ports) (p : Item) :
    beginRing.time (n,s,q,p) ≤ 1900*(n+1) := by
  have := edit_time false n s p
  unfold beginRing; scalar_time; omega

theorem attach_time (n : ℕ) (s : Board) (q : List Ports) (t : Trace) (p : Item) :
    attach.time (n,s,q,t,p) ≤ 2100*(n+1) := by
  have := edit_time false n s p
  unfold attach
  rw [time_branch]
  split
  · rw [time_branch]
    split <;> unfold other <;> scalar_time <;> omega
  · unfold other; scalar_time; omega

theorem follow_time (n : ℕ) (s : Board) (q : List Ports) (t : Trace) :
    follow.time (n,s,q,t) ≤ 2550*(n+1) := by
  have := Near.Peel.P.read_time n s.1 t.2.1
  have := entry_time n s (Near.Peel.read n s.1 t.2.1).2
  have := attach_time n s q t (Peel.entry n s (Near.Peel.read n s.1 t.2.1).2)
  unfold follow; scalar_time; omega

theorem move_time (n : ℕ) (s : State) : move.time (n,s) ≤ 2600*(n+1) := by
  unfold move; scalar_time
  cases s.2.2 with
  | none =>
    have := Trie.P.summary_time (W:=ℝ) s.1.2
    cases Trie.summary s.1.2 with
    | none => simp only [Option.elim]; omega
    | some p => have := beginRing_time n s.1 s.2.1 p; simp only [Option.elim]; omega
  | some t =>
    have := follow_time n s.1 s.2.1 t
    simp only [Option.elim]; omega

theorem tick_time (n : ℕ) (s : Progress) : tick.time (n,s) ≤ 2650*(n+1) := by
  unfold tick; scalar_time
  cases s with
  | none => simp only [Option.elim]; omega
  | some p => have := move_time n p; simp only [Option.elim]; omega

theorem walk_time (n : ℕ) (s : Board) (w : List Item) :
    walk.time (n,s,w) ≤ 2700*(n+1)*w.length+30 := by
  unfold walk
  apply le_trans (scan_le _ _ _ _ (2650*(n+1)+20) ?_)
  · scalar_time; ring_nf; omega
  · intro _ _ z; have := tick_time n z; scalar_time; omega

theorem bounded_time (n : ℕ) (s : Board) (i : ℕ) : bounded.time (n,s,i) ≤ 160*(n+1) := by
  have := Near.Peel.P.read_time n s.1 i
  unfold bounded; scalar_time; rw [nat_time]; omega

theorem ok_time (n : ℕ) (s : Board) (w : List Item) :
    ok.time (n,s,w) ≤ 425*(n+1)*w.length+20 := by
  unfold ok
  apply le_trans (checkAll_le _ _ _ (320*(n+1)+50) ?_)
  · scalar_time; ring_nf; omega
  · intro p _
    have := bounded_time n s p.2.1
    have := bounded_time n s p.2.2
    scalar_time; omega

theorem outcome_time (z : Progress) : outcome.time z ≤ 25 := by
  unfold outcome; scalar_time; cases z <;> simp only [Option.elim] <;> omega

end
end GM.Peel.P
