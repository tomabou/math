import FastLDMI.HI.Code.Scan

/-!
# Scalar entries for borders, pivots and deletion

A pivot entry uses six underlying entries and fixed scalar arithmetic.
No full pivot is used as an instruction.
-/
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace FastLDMI.HI.Code
open LDMI Finset Sum

variable {T I R A : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

abbrev BorderInput (U K : Type) := Mat U K × Finset U × U × U × U × U
abbrev DeleteInput (U K : Type) := Mat U K × U × U

local notation "W" => V T I R
local notation "E" => BorderInput W K
local notation "D" => DeleteInput W K

def bordered (p : E) :=
  beforePivot p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

def borderCell : Cell z K (fun p : (E × W) × W => bordered K p.1.1 p.1.2 p.2) 3000 := by
  let q := Cell.left z K (E × W) W
  let p := q.fst
  let i := q.snd
  let j := Cell.right z K (E × W) W
  let A := p.fst
  let H := p.snd.fst
  let b := p.snd.snd.fst
  let r := p.snd.snd.snd.fst
  let c := p.snd.snd.snd.snd.fst
  let g := p.snd.snd.snd.snd.snd
  let zero : Cell z K (fun _ : (E × W) × W => (0:K)) 1 := .op .zero
  let one : Cell z K (fun _ : (E × W) × W => (1:K)) 1 := .op .one
  let minus := one.use .neg
  let ii := (H.hasV i).branch ((A.entry c i).use .neg) zero
  let ij := (H.hasV j).branch ((A.entry c j).use .neg) zero
  let oi := (H.hasV i).branch zero ((A.entry g i).div (A.entry c g))
  let oj := (H.hasV j).branch zero ((A.entry g j).div (A.entry c g))
  let old := (j.eqV b).branch (ii.use .neg) ((j.eqV r).branch (oi.use .neg) (A.entry i j))
  let tip := (i.eqV r).branch ((j.eqV b).branch (minus.use .neg) oj) old
  let bud := (i.eqV b).branch ((j.eqV r).branch minus ij) tip
  exact ((i.eqV j).branch zero bud).cap (m := 3000) (by simp only [Atom.ticks]; omega)

def pivotCell {a : A → Mat W K} {b r : A → W}
    (get : Cell z K (fun p : (A × W) × W => a p.1.1 p.1.2 p.2) 3000)
    (B : Cell z K b 100) (R : Cell z K r 100) :
    Cell z K (fun p : (A × W) × W => pivot (a p.1.1) (b p.1.1) (r p.1.1) p.1.2 p.2) 30000 := by
  let q := Cell.left z K (A × W) W
  let env := q.fst
  let i := q.snd
  let j := Cell.right z K (A × W) W
  let bud := env.seq B
  let tip := env.seq R
  let zero : Cell z K (fun _ : (A × W) × W => (0:K)) 1 := .op .zero
  let one : Cell z K (fun _ : (A × W) × W => (1:K)) 1 := .op .one
  let ib := ((env.pair i).pair bud).seq get
  let it := ((env.pair i).pair tip).seq get
  let jb := ((env.pair j).pair bud).seq get
  let jt := ((env.pair j).pair tip).seq get
  let bt := ((env.pair bud).pair tip).seq get
  let l := ib.binary ((i.eqV bud).branch one zero) .add
  let m := it.binary ((i.eqV tip).branch one zero) .add
  let u := jb.binary ((j.eqV bud).branch one zero) .add
  let v := jt.binary ((j.eqV tip).branch one zero) .add
  let minor := (m.binary u .times).binary (l.binary v .times) .minus
  exact (get.binary (minor.binary bt.inv .times) .add).cap (m := 30000) (by simp only [Atom.ticks]; omega)

def insertCell : Cell z K (fun p : (E × W) × W =>
    pivot (bordered K p.1.1) p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.2 p.2) 30000 := by
  let x := Cell.input z K E
  exact pivotCell z K (a := bordered K) (borderCell z K)
    (x.snd.snd.fst.cap (by simp only [Atom.ticks]; omega)) (x.snd.snd.snd.fst.cap (by simp only [Atom.ticks]; omega))

def stripCell : Cell z K (fun p : (D × W) × W =>
    strip p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) 32000 := by
  let f := Cell.input z K D
  let a := Cell.left z K (D × W) W
  let x := a.fst
  let i := a.snd
  let j := Cell.right z K (D × W) W
  let b := x.snd.fst
  let r := x.snd.snd
  let s := (i.eqV b).not.and (i.eqV r).not
  let t := (j.eqV b).not.and (j.eqV r).not
  let p := pivotCell z K (a := fun y : D => y.1) (b := fun y => y.2.1) (r := fun y => y.2.2)
    ((x.fst.entry i j).cap (by simp only [Atom.ticks]; omega))
    (f.snd.fst.cap (by simp only [Atom.ticks]; omega)) (f.snd.snd.cap (by simp only [Atom.ticks]; omega))
  exact ((s.and t).branch p (.op .zero)).cap (m := 32000) (by simp only [Atom.ticks]; omega)

end FastLDMI.HI.Code
