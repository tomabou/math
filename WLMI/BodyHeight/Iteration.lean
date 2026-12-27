import WLMI.BodyHeight.Sampling
import WLMI.BodyHeight.Simple

/-! # Edge lengths across arbitrarily many rounds, including discarded trials -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q J : ℕ} {x y : V} {L : List Event}
  {K : Type} [Field K] [DecidableEq K] {a b c : Twin.Tree}

structure Stage (w : Fin n → ℚ) (u d : ℕ) (L : List Event) (q : ℕ) (a : Twin.Tree) (x : V) : Prop where
  safe : Segment w u d (L ++ ev a x)
  edge : Lengths w u (L ++ ev a x) q (out a x).fst

theorem Stage.seq (h : Stage w u d (L ++ ev a x) q b (out a x)) :
    Stage w u d L q (.seq a b) x := by
  constructor
  · exact h.safe.seq
  · rw [ev_seq,out_seq,←List.append_assoc]
    exact h.edge

theorem weight_table (a b : Twin.Tree)
    (h : Lengths w u (L ++ ev a x) q (out a x).fst) :
    let t : Twin.Tree := .pair (.seq a (tree (Ball.weightCode (K:=K) (n:=q)).program)) b
    Lengths w u (L ++ ev t x) q (out t x).fst := by
  dsimp only
  rw [ev_pair,out_pair,ev_seq,out_seq,←List.append_assoc,←List.append_assoc]
  exact (length_update (K:=K) h).extend _

theorem init_stage (hs : Segment w u d L) (x : V) :
    Stage w u d L q (tree (Ball.firstCode (K:=K) (m:=m) (n:=q)).program) x := by
  constructor
  · exact plain_segment rfl hs
  · apply weight_table
    change Lengths _ _ _ _ (out (.pair _ _) x).fst
    rw [out_pair]
    exact Lengths.ones _ _

theorem more_stage (hs : Segment w u d L) (h : Lengths w u L q x.fst.fst) :
    Stage w u d L q (tree (Ball.moreCode (K:=K) (m:=m) (n:=q)).program) x := by
  constructor
  · exact plain_segment rfl hs
  · apply weight_table
    change Lengths _ _ _ _ (out (.pair _ _) x).fst
    rw [out_pair]
    exact h.extend _

variable {P : Ball.Engine K m q J} {B : Ball.Flags K q J}

def initTree (q : ℕ) : Twin.Tree := .pair (.atom .copy) (.table q (.atom .one))
def transfer : Twin.Tree := .pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))

theorem initial_round (i : Fin q) (b : ℕ) (hd : 6 ≤ d)
    (hp : EngineSafe w u d P) (hb : FlagsSafe w u d B)
    (hs : Segment w u d L) (x : V) :
    Stage w u d L q (tree (Ball.measureCode P B i b 0).program) x := by
  let t := tree (Ball.sampleCode P B i b).program
  let init := tree (Ball.firstCode (K:=K) (m:=m) (n:=q)).program
  change Stage w u d L q (.seq (.seq (initTree q) t) init) x
  apply Stage.seq
  apply init_stage
  apply Segment.seq
  apply sample i b hd hp hb
  · exact plain_segment rfl hs
  · unfold initTree
    rw [out_pair]
    exact Lengths.ones _ _

theorem following (i : Fin q) (b : ℕ) (hd : 6 ≤ d)
    (hp : EngineSafe w u d P) (hb : FlagsSafe w u d B)
    (hs : Segment w u d L) (h : Lengths w u L q x.snd.fst) :
    let t := tree (Ball.sampleCode P B i b).program
    let next := tree (Ball.moreCode (K:=K) (m:=m) (n:=q)).program
    Stage w u d L q (.seq (.pair (.atom .snd) (.seq transfer t)) next) x := by
  dsimp only
  apply Stage.seq
  apply more_stage
  · apply Segment.pair
    apply Segment.seq
    apply sample i b hd hp hb
    · exact plain_segment rfl (plain_segment rfl hs)
    · unfold transfer
      rw [out_pair]
      exact (h.extend _).extend _
  · rw [out_pair]
    exact h.extend _

theorem measure (i : Fin q) (b k : ℕ) (hd : 6 ≤ d)
    (hp : EngineSafe w u d P) (hb : FlagsSafe w u d B)
    (hs : Segment w u d L) (x : V) :
    Stage w u d L q (tree (Ball.measureCode P B i b k).program) x := by
  induction k generalizing L with
  | zero => exact initial_round i b hd hp hb hs x
  | succ k ih =>
    let t := tree (Ball.sampleCode P B i b).program
    let next := tree (Ball.moreCode (K:=K) (m:=m) (n:=q)).program
    let prev := tree (Ball.measureCode P B i b k).program
    change Stage w u d L q (.seq (.pair (.atom .copy) prev)
      (.seq (.pair (.atom .snd) (.seq transfer t)) next)) x
    have h := ih (L:=L ++ ev (.atom .copy) x) (plain_segment rfl hs)
    apply Stage.seq
    apply following i b hd hp hb
    · exact h.safe.pair
    · rw [ev_pair,out_pair,←List.append_assoc]
      exact h.edge

theorem quantile (i : Fin q) (b : ℕ) (h : 0 < Ball.iterations b J)
    (hd : 6 ≤ d) (hp : EngineSafe w u d P) (hb : FlagsSafe w u d B) :
    Tame w u d (tree (Ball.quantileCode P B i h).program) := by
  apply Tame.seq
  · apply Tame.seq
    · exact plain_tame rfl
    · intro x
      exact (measure i b _ hd hp hb (L:=[]) (by intro a e b h; simp at h) x).safe
  · exact plain_tame rfl

end WLMI.BodyHeight
