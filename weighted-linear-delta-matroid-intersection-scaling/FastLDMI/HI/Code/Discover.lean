import FastLDMI.HI.Code.Tie

/-! # Reading endpoints and dispatching an unvisited real pair -/
set_option maxHeartbeats 700000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "S" => Session T I R K
local notation "N" => size T I R
local notation "A" => S × W × I

def rootTag : Cell z K (fun a : W => a.isLeft = true) 10 := by
  let a := Cell.input z K W
  apply ((a.cases (.op .truth) (.op .falsity)).cap (m := 10) (of_decide_eq_true rfl)).cast
  intro i; cases i <;> simp

def readEnds : Plan z K (fun p : W × W => readTerminals p.1 p.2)
    (fun _ => 200*N) := by
  let p := Cell.left z K (W × W) T
  let i := (Cell.right z K (W × W) T).asRoot
  let tags := (p.fst.seq (rootTag z K)).and (p.snd.seq (rootTag z K))
  let hit := (i.eqV p.fst).or (i.eqV p.snd)
  apply (Plan.mask .terminals (tags.and hit)).fit
  · rintro ⟨c|c,g|g⟩ <;> ext <;> simp [readTerminals]
  intro x
  have := Lane.small z .terminals
  simp only [Atom.ticks]; omega

def allocate : Cell z K (fun s : S => z.take s.board.used) 20 :=
  ((((Cell.input z K S).use .board).use .used).count .reserve |>.use .key).cap
    (of_decide_eq_true rfl)

def orient : Cell z K (fun p : A => p.1.board.orient p.2.1 p.2.2) 200 := by
  let a := Cell.input z K (A)
  let b := a.fst.use .board
  let x := a.snd.snd.asFst
  let y := a.snd.snd.asSnd
  let h := (b.cell a.snd.fst x).use .isZero
  exact (h.branch (y.pair x) (x.pair y)).cap (m := 200) (of_decide_eq_true rfl)

def discoverTime (p : A) := 2000 +
  match z.take p.1.board.used with
  | none => 200*(1+p.1.log.length)
  | some j =>
    let pair := p.1.board.orient p.2.1 p.2.2
    openTime z K (p.1,p.2.1,p.2.2,j,pair.1,pair.2)

def discover : Plan z K (fun p : A => z.discover p.1 p.2.1 p.2.2) (discoverTime z K) := by
  let p := Cell.input z K (A)
  let key := p.fst.seq (allocate z K)
  let miss := p.fst.plan.seq (clock z K) |>.use (.inL (B := Victory T I))
  let x := Cell.left z K (A) R
  let j := Cell.right z K (A) R
  let direction := x.seq (orient z K)
  let args := x.fst.pair (x.snd.fst.pair (x.snd.snd.pair (j.pair direction)))
  let hit := args.plan.seq (openDouble z K) |>.use (.inL (B := Victory T I))
  apply (key.plan.option miss hit).fit
  · intro x
    simp only [Schedule.discover,id_eq]
    cases z.take x.1.board.used <;> rfl
  intro x
  simp only [discoverTime,Atom.ticks,id_eq]
  cases z.take x.1.board.used <;> simp only [←Nat.add_assoc,Prod.mk.eta] <;> ring_nf <;> omega

variable {z K} {M : Mat (Axes T I) K} {s : Session T I R K}
    {i : I} {u : V T I R}

theorem discover_bound (ok : Good z M s) (bound : s.round < N)
    (room : 2 * Fintype.card I < Fintype.card R)
    (h : Visit s.board s.round i u (s.board.orient u i).1 (s.board.orient u i).2) :
    discoverTime z K (s,u,i) ≤ 1200000*N := by
  obtain ⟨j,fresh,get,_⟩ := ok.spare room
  simp only [discoverTime,get]
  have := open_bound ok bound h fresh
  have pos : 0 < N := size.pos
  omega

end FastLDMI.HI.Code
