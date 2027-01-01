import FastLDMI.HI.Code.Commit

/-! # Concrete updates for a discovery -/
set_option maxHeartbeats 1200000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
open scoped symmDiff
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

abbrev Birth (T I R K : Type) :=
  Session T I R K × V T I R × I × R × V T I R × V T I R

local notation "W" => V T I R
local notation "N" => size T I R
local notation "P" => Birth T I R K

def newLabel (x : P) (y : W) :=
  let B := x.1.board
  let c := x.2.1
  let j := x.2.2.2.1
  let g := x.2.2.2.2.1
  let u := x.2.2.2.2.2
  if y = tip j then B.level c else
    if y ∈ ({g,u} : Finset W) then B.level c + 1 else B.level y

def newMask (x : P) (y : W) :=
  let B := x.1.board
  let c := x.2.1
  let i := x.2.2.1
  let j := x.2.2.2.1
  let u := x.2.2.2.2.2
  if y = u then B.mask c ∆ {i} else if y = tip j then B.mask c else B.mask y

def newMatrix (x : P) : BorderInput W K :=
  let j := x.2.2.2.1
  let g := x.2.2.2.2.1
  let u := x.2.2.2.2.2
  (x.1.board.matrix,{g,u},bud j,tip j,x.2.1,g)

def birth (x : P) : Update T I R K :=
  let B := x.1.board
  let c := x.2.1
  let i := x.2.2.1
  let j := x.2.2.2.1
  let g := x.2.2.2.2.1
  let u := x.2.2.2.2.2
  let X : Finset W := {g,u}
  let H := insert (bud j) (insert (tip j) X)
  let M := insertPair B.matrix X (bud j) (tip j) c g
  ((B,x.1.round),(M,newLabel K x,newMask K x),(insert i B.seen,insert j B.used),
    ((H,{u}),X,{tip j}),(bud j,c),(c,u),fun _ => c)

def labelPlan : Plan z K (fun p : P => newLabel K p) (fun _ => 500*N) := by
  let a := Cell.left z K P W
  let y := Cell.right z K P W
  let b := a.fst.use .board
  let c := a.snd.fst
  let j := a.snd.snd.snd.fst
  let g := a.snd.snd.snd.snd.fst
  let u := a.snd.snd.snd.snd.snd
  let base := b.level c
  let high := base.binary (.op .oneNat) .plus
  let select := (y.eqV g).or (y.eqV u)
  let label := (y.eqV j.asTip).branch base (select.branch high (b.level y))
  apply (Plan.tab .vertex label).fit
  · intro x; funext y; simp [newLabel,tip]
  intro x; simp only [Atom.ticks,Lane.axis,axis_len,size]; omega

def newMaskPlan : Plan z K (fun p : P => newMask K p) (fun _ => 500*N) := by
  let p := Cell.input z K P
  let b := p.fst.use .board
  let c := p.snd.fst
  let i := p.snd.snd.fst
  let j := p.snd.snd.snd.fst
  let u := p.snd.snd.snd.snd.snd
  let m := b.mask c
  let omitI := i.plan.seq (singleton z K .real)
  let n := m.plan.xor omitI .real
  let a := ((b.use .masks).pair (j.asTip.pair m)).plan.seq (overwrite z K .mask)
  apply ((a.pair (u.plan.pair n)).seq (overwrite z K .mask)).fit
  · intro x; rfl
  intro x
  have pos : 0 < N := size.pos
  simp only [Atom.ticks]; omega

end FastLDMI.HI.Code
