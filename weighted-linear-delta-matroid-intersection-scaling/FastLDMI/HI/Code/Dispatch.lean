import FastLDMI.HI.Code.Discover

/-! # Final tests of a contraction -/
set_option maxHeartbeats 1500000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
open scoped symmDiff
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

abbrev Junction (T I R K : Type) := Session T I R K × V T I R × V T I R × V T I R ×
    V T I R × Finset (V T I R) × Finset (V T I R)

local notation "W" => V T I R
local notation "S" => Session T I R K
local notation "N" => size T I R
local notation "J" => Junction T I R K
local notation "D" => Move T I R K

def toMerge (p : J) : Merge T I R K :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.2.1 ∪ p.2.2.2.2.2.2)

def fuse : Plan z K (toMerge K (T := T) (I := I) (R := R)) (fun _ => 300*N) := by
  let p := Cell.input z K J
  let left := p.snd.snd.snd.snd.snd.fst
  let right := p.snd.snd.snd.snd.snd.snd
  let both := left.plan.unite right.plan .vertex
  let args := p.fst.plan.pair (p.snd.fst.plan.pair (p.snd.snd.fst.plan.pair
    (p.snd.snd.snd.fst.plan.pair both)))
  apply args.cap
  intro x
  have pos : 0 < N := size.pos
  simp only [Atom.ticks]; omega

def success (p : J) : D :=
  inr ⟨p.1.round,readTerminals p.2.2.2.1 p.2.2.2.2.1,
    p.1.board.mask p.2.1 ∆ p.1.board.mask p.2.2.1⟩

def victory : Plan z K (fun p : J => success K p) (fun _ => 1000*N) := by
  let p := Cell.input z K J
  let b := p.fst.use .board
  let data := (p.snd.snd.snd.fst.pair p.snd.snd.snd.snd.fst).plan.seq (readEnds z K)
  let path := (b.mask p.snd.fst).plan.xor (b.mask p.snd.snd.fst).plan .real
  let args := (p.fst.use .round).plan.pair (data.pair path)
  apply ((args.use .makeVictory).use (.inR (A := S))).cap
  intro x
  have pos : 0 < N := size.pos
  simp only [Atom.ticks]; omega

def readyTie (p : J) : D :=
  match z.take p.1.board.used with
  | none => inl p.1.clock
  | some j =>
    match p.1.board.firstStep z.axis p.2.2.2.2.2.1 p.2.2.2.1 with
    | none => inl p.1.clock
    | some f => inl (tieReady K (toMerge K p,f,j))

def readyTime (p : J) := 2000*N +
  match z.take p.1.board.used with
  | none => 200*(1+p.1.log.length)
  | some j =>
    match p.1.board.firstStep z.axis p.2.2.2.2.2.1 p.2.2.2.1 with
    | none => 200*(1+p.1.log.length)
    | some f => tieTime z K (toMerge K p,f,j)

def initTie : Plan z K (readyTie z K) (readyTime z K) := by
  let p := Cell.input z K J
  let key := p.fst.seq (allocate z K)
  let miss := p.fst.plan.seq (clock z K) |>.use (.inL (B := Victory T I))
  let point := (p.fst.use .board).pair (p.snd.snd.snd.snd.snd.fst.pair p.snd.snd.snd.fst)
  let first := (point.plan.seq (firstStep z K)).first R
  let f := Cell.right z K (J × R) W
  let j := (Cell.left z K (J × R) W).snd
  let args := ((fuse z K).first R |>.first W).pair (f.pair j).plan
  let hit := args.seq (attach z K) |>.use (.inL (B := Victory T I))
  apply (key.plan.option miss (first.option (miss.first R) hit)).fit
  · intro x
    simp only [readyTie,id_eq]
    cases z.take x.1.board.used <;>
      cases x.1.board.firstStep z.axis x.2.2.2.2.2.1 x.2.2.2.1 <;> rfl
  intro x
  have pos : 0 < N := size.pos
  simp only [readyTime,Atom.ticks,id_eq]
  cases z.take x.1.board.used <;>
    cases x.1.board.firstStep z.axis x.2.2.2.2.2.1 x.2.2.2.1 <;>
    simp only [←Nat.add_assoc] <;> ring_nf <;> omega

end FastLDMI.HI.Code
