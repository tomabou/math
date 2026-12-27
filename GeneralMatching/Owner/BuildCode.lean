import GeneralMatching.Owner.Initialize

/-! 部分木の計数と代表表の初期化費用。 -/
namespace GM.Owner.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def score : Code ℝ (fun x : ℕ × List Tag => Owner.score x.1 x.2) :=
  let a := arg.snd.snd
  let b := arg.snd.fst
  let sum := a.fst.binary b.fst .plusI
  let best := branch (b.snd.fst.binary a.fst .leI) a b.snd
  backward arg.snd ((atom .zeroI).pair ((atom .zeroI).pair arg.fst)) (sum.pair best)

def summarize : Code ℝ (fun x : ℕ × List Tag => Owner.summarize x.1 x.2) :=
  score.seq ((arg.fst.binary (atom .oneI) .plusI).pair arg.snd.snd)

def sizeAt : Code ℝ (fun x : ℕ × Tags × ℕ => Owner.sizeAt x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary ((atom .zeroI).pair (atom .zeroI)) .getD

def count : Code ℝ (fun x : ℕ × Tags × Named => Owner.count x.1 x.2.1 x.2.2) :=
  let a := arg.snd.snd.snd.map ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.fst)).seq sizeAt)
  (arg.snd.snd.fst.pair a).seq summarize

def tags : Code ℝ (fun x : ℕ × Listing => Owner.tags x.1 x.2) :=
  (arg.fst.pair (arg.snd.pair arg.fst)).seq (GM.P.reversePass count)

abbrev Row := (ℕ × Tags × Indices) × Atlas × Named

def markAt : Code ℝ (fun x : Row => Owner.markAt x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let i := arg.snd.snd.fst
  let p := (arg.fst.fst.pair (arg.fst.snd.snd.pair i)).seq Trie.P.get
  let x := arg.fst.fst
  let v := arg.fst.snd.snd.fst
  let r := (x.fst.pair (x.snd.fst.pair arg.snd)).seq sizeAt
  let s := (x.fst.pair (x.snd.fst.pair v)).seq sizeAt
  let w := (x.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq pin
  caseOpt p (i.pair (atom .none)) (branch (s.snd.binary r.snd .eqI)
    w (v.pair (r.snd.unary .some)))

def install : Code ℝ (fun x : ℕ × Listing × Tags => Owner.install x.1 x.2.1 x.2.2) :=
  let p := (arg.fst.pair arg.snd.fst).seq GM.P.parents
  (arg.fst.pair (arg.snd.fst.pair (arg.fst.pair (arg.snd.snd.pair p)))).seq (GM.P.forward markAt)

theorem score_time (i : ℕ) (l : List Tag) : score.time (i,l) ≤ 95*l.length+25 := by
  unfold score
  apply le_trans (backward_le _ _ _ _ 70 ?_)
  · scalar_time; omega
  · intros; scalar_time; split <;> omega

theorem summarize_time (i : ℕ) (l : List Tag) : summarize.time (i,l) ≤ 95*l.length+50 := by
  have := score_time i l
  unfold summarize; scalar_time; omega

theorem sizeAt_time (n : ℕ) (q : Tags) (i : ℕ) : sizeAt.time (n,q,i) ≤ 151*n+55 := by
  have := Trie.P.get_time (W:=ℝ) n i q
  unfold sizeAt; scalar_time; omega

theorem count_time (n : ℕ) (q : Tags) (v : Named) :
    count.time (n,q,v) ≤ (151*n+250)*v.2.length+95 := by
  have := summarize_time v.1 (v.2.map fun a => Owner.sizeAt n q a.1)
  unfold count
  rw [time_seq,time_pair]
  have vm := map_le (W:=ℝ) (Γ:=ℕ × Tags × Named) arg.snd.snd.snd
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.fst)).seq sizeAt) (n,q,v) (151*n+85)
    (by intro i _; have := sizeAt_time n q i.1; scalar_time; omega)
  scalar_time
  simp only [Nat.add_mul,List.length_map,snd,fst,arg,time_seq,time_atom,Op.steps] at *
  generalize summarize.time (v.1,v.2.map fun a => Owner.sizeAt n q a.1) = k at *
  omega

theorem tags_time (n : ℕ) (l : Listing) : tags.time (n,l) ≤
    (231*n+300)*l.length+(151*n+250)*cells l+40 := by
  have := GM.P.reverse_time count n l n (151*n+250) 95 (fun a _ t => count_time n t a)
  unfold tags; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem markAt_time (n : ℕ) (q : Tags) (d : Indices) (t : Atlas) (v : Named) :
    markAt.time ((n,q,d),t,v) ≤ 755*n+480 := by
  have := Trie.P.get_time (W:=ℝ) n v.1 d
  have := sizeAt_time n q v.1
  unfold markAt; scalar_time
  cases Trie.get n d v.1 with
  | none => simp only [Option.elim]; omega
  | some j =>
    have := sizeAt_time n q j
    have := pin_time n t j
    simp only [Option.elim]
    split <;> omega

theorem install_time (n : ℕ) (l : Listing) (q : Tags) :
    install.time (n,l,q) ≤ (986*n+720)*l.length+(231*n+220)*cells l+90 := by
  have := GM.P.parents_time n l
  have := GM.P.forward_time markAt n l (n,q,GM.parents n l) (755*n+480)
    (fun a _ t => markAt_time n q _ t a)
  unfold install; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

end
end GM.Owner.P

