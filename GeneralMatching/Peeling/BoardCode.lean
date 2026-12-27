import GeneralMatching.Peeling.Result
import GeneralMatching.Data.Scan

/-! 入射表の操作と次数一の除去の費用。 -/
namespace GM.Peel.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def changeAt (add : Bool) : Code ℝ (fun x : ℕ × Near.Peel.Rows × ℕ × ℕ =>
    Peel.changeAt add x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let u := arg.snd.snd.fst
  let old := (arg.fst.pair (arg.snd.fst.pair u)).seq Near.Peel.P.read
  let val := (old.pair arg.snd.snd.snd).seq (Near.Peel.P.change add)
  (arg.fst.pair (arg.snd.fst.pair (u.pair val))).seq Near.Peel.P.write

def edit (add : Bool) : Code ℝ (fun x : ℕ × Board × Item => Peel.edit add x.1 x.2.1 x.2.2) :=
  let p := arg.snd.snd
  let key := p.fst
  let left := (arg.fst.pair (arg.snd.fst.fst.pair (p.snd.fst.pair key))).seq (changeAt add)
  let a := (arg.fst.pair (left.pair (p.snd.snd.pair key))).seq (changeAt add)
  let v := branch (atom (.flag add)) (p.unary .some) (atom .none)
  a.pair ((arg.fst.pair (arg.snd.fst.snd.pair (key.pair v))).seq Trie.P.write)

def load : Code ℝ (fun x : ℕ × List Item => Peel.load x.1 x.2) :=
  backward arg.snd (((atom .empty).pair (.atom .empty)).pair (.atom .empty))
    ((arg.fst.fst.pair arg.snd).seq (edit true))

def entry : Code ℝ (fun x : ℕ × Board × ℕ => Peel.entry x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Trie.P.get).binary
    ((atom .zeroI).pair ((atom .zeroI).pair (.atom .zeroI))) .getD

def other : Code ℝ (fun x : Item × ℕ => Peel.other x.1 x.2) :=
  (arg.fst.snd.fst.binary arg.fst.snd.snd .plusI).binary arg.snd .minusI

def marked : Code ℝ (fun x : ℕ × Choice × ℕ => Peel.marked x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Trie.P.get).binary
    (atom (.flag false)) .getD

def add : Code ℝ (fun x : ℕ × Choice × ℕ × ℕ => Peel.add x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair (arg.snd.snd.snd.pair (atom (.flag true))))).seq
    Trie.P.store).pair (arg.snd.snd.fst.binary arg.snd.fst.snd .cons)

def claim : Code ℝ (fun x : ℕ × Choice × ℕ × ℕ × ℕ =>
    Peel.claim x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let l := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq marked
  let r := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.snd)).seq marked
  branch (l.binary r .orB) arg.snd.fst ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).seq add)

def takeOne : Code ℝ (fun x : ℕ × First × Port => Peel.takeOne x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let p := (arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd.snd)).seq entry
  let q := (p.pair arg.snd.snd.fst).seq other
  ((arg.fst.pair (arg.snd.fst.fst.pair p)).seq (edit false)).pair
    ((arg.fst.pair (arg.snd.fst.snd.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.pair q)))).seq claim)

def step : Code ℝ (fun x : ℕ × First => Peel.step x.1 x.2) :=
  caseOpt (arg.snd.fst.fst.snd.seq Trie.P.summary) arg.snd
    ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq takeOne)

def strip : Code ℝ (fun x : ℕ × List Item => Peel.strip x.1 x.2) :=
  scan arg.snd (load.pair ((atom .empty).pair (.atom .nil)))
    ((arg.fst.fst.pair arg.snd.fst).seq step)

theorem changeAt_time (a : Bool) (n : ℕ) (r : Near.Peel.Rows) (i e : ℕ) :
    (changeAt a).time (n,r,i,e) ≤ 650*(n+1) := by
  have := Near.Peel.P.read_time n r i
  have := Near.Peel.P.change_time a (Near.Peel.read n r i) e
  have := Near.Peel.P.write_time n r i (Near.Peel.change a (Near.Peel.read n r i) e)
  unfold changeAt; scalar_time; omega

theorem edit_time (a : Bool) (n : ℕ) (s : Board) (p : Item) :
    (edit a).time (n,s,p) ≤ 1700*(n+1) := by
  have := changeAt_time a n s.1 p.2.1 p.1
  have := changeAt_time a n (Peel.changeAt a n s.1 p.2.1 p.1) p.2.2 p.1
  have := Trie.P.write_time (W:=ℝ) n p.1 s.2 (if a then some p else none)
  unfold edit; scalar_time
  split_ifs at * <;> omega

theorem load_time (n : ℕ) (w : List Item) :
    load.time (n,w) ≤ 1750*(n+1)*w.length+15 := by
  unfold load
  apply le_trans (backward_le _ _ _ _ (1700*(n+1)+10) ?_)
  · scalar_time; ring_nf; omega
  · intro p _ s
    have := edit_time true n s p
    scalar_time; omega

theorem entry_time (n : ℕ) (s : Board) (e : ℕ) :
    entry.time (n,s,e) ≤ 151*n+80 := by
  have := Trie.P.get_time (W:=ℝ) n e s.2
  unfold entry; scalar_time; omega

theorem marked_time (n : ℕ) (z : Choice) (i : ℕ) :
    marked.time (n,z,i) ≤ 151*n+80 := by
  have := Trie.P.get_time (W:=ℝ) n i z.1
  unfold marked; scalar_time; omega

theorem add_time (n : ℕ) (z : Choice) (e i : ℕ) :
    add.time (n,z,e,i) ≤ 231*n+160 := by
  have := Trie.P.store_time n z.1 i true
  unfold add; scalar_time; omega

theorem claim_time (n : ℕ) (z : Choice) (i e j : ℕ) :
    claim.time (n,z,i,e,j) ≤ 600*(n+1) := by
  have := marked_time n z i
  have := marked_time n z j
  have := add_time n z e j
  unfold claim; scalar_time
  split <;> omega

theorem takeOne_time (n : ℕ) (s : First) (p : Port) :
    takeOne.time (n,s,p) ≤ 2700*(n+1) := by
  have := entry_time n s.1 p.2
  have := edit_time false n s.1 (Peel.entry n s.1 p.2)
  have := claim_time n s.2 p.1 p.2 (Peel.other (Peel.entry n s.1 p.2) p.1)
  unfold takeOne other
  scalar_time; omega

theorem step_time (n : ℕ) (s : First) : step.time (n,s) ≤ 2800*(n+1) := by
  have := Trie.P.summary_time (W:=ℝ) s.1.1.2
  unfold step; scalar_time
  cases Trie.summary s.1.1.2 with
  | none => simp only [Option.elim]; omega
  | some p => have := takeOne_time n s p; simp only [Option.elim]; omega

theorem strip_time (n : ℕ) (w : List Item) :
    strip.time (n,w) ≤ 4700*(n+1)*w.length+30 := by
  unfold strip
  apply le_trans (scan_le _ _ _ _ (2800*(n+1)+15) ?_)
  · have := load_time n w; scalar_time; ring_nf at *; omega
  · intro _ _ s
    have := step_time n s
    scalar_time; omega

end
end GM.Peel.P
