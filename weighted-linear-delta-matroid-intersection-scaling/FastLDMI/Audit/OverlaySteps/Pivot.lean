import FastLDMI.Audit.OverlaySteps.Scalar

/-! Physical realizations of the exact existing HI pivot cells. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Format
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 8192


abbrev border (U K : Type) [Fintype U] : Format (BorderInput U K) :=
  (matrix U K).pair ((marks U).pair ((direct U).pair ((direct U).pair ((direct U).pair (direct U)))))

abbrev remove (U K : Type) : Format (DeleteInput U K) :=
  (matrix U K).pair ((direct U).pair (direct U))

local notation "W" => V T I R
local notation "J" => direct W
local notation "E" => border W K
local notation "D" => remove W K

namespace Realize

def before : Realize (((E).pair J).pair J) (direct K) (borderCell z K) := by
  let q := left z K ((E).pair J) J
  let p := q.fst
  let i := q.snd
  let j := right z K ((E).pair J) J
  let A := p.fst
  let H := p.snd.fst
  let b := p.snd.snd.fst
  let r := p.snd.snd.snd.fst
  let c := p.snd.snd.snd.snd.fst
  let g := p.snd.snd.snd.snd.snd
  let z₀ := zero z K (((E).pair J).pair J)
  let minus := (one z K (((E).pair J).pair J)).neg
  let ii := (H.hasV i).branch (A.entry c i).neg z₀
  let ij := (H.hasV j).branch (A.entry c j).neg z₀
  let oi := (H.hasV i).branch z₀ ((A.entry g i).div (A.entry c g))
  let oj := (H.hasV j).branch z₀ ((A.entry g j).div (A.entry c g))
  let old := (j.eqV b).branch ii.neg ((j.eqV r).branch oi.neg (A.entry i j))
  let tip := (i.eqV r).branch ((j.eqV b).branch minus.neg oj) old
  let bud := (i.eqV b).branch ((j.eqV r).branch minus ij) tip
  unfold borderCell
  apply Realize.cap
  exact (i.eqV j).branch z₀ bud

def cross {A : Type} {l : Format A} {a : A → Mat W K} {b r : A → W}
    {get : Cell z K (fun p : (A × W) × W => a p.1.1 p.1.2 p.2) 3000}
    {B : Cell z K b 100} {R₀ : Cell z K r 100}
    (u : Realize ((l.pair J).pair J) (direct K) get)
    (p : Realize l J B) (v : Realize l J R₀) :
    Realize ((l.pair J).pair J) (direct K) (pivotCell z K (a := a) get B R₀) := by
  let q := left z K (l.pair J) J
  let env := q.fst
  let i := q.snd
  let j := right z K (l.pair J) J
  let bud := env.seq p
  let tip := env.seq v
  let z₀ := zero z K ((l.pair J).pair J)
  let o := one z K ((l.pair J).pair J)
  let ib := ((env.pair i).pair bud).seq u
  let it := ((env.pair i).pair tip).seq u
  let jb := ((env.pair j).pair bud).seq u
  let jt := ((env.pair j).pair tip).seq u
  let bt := ((env.pair bud).pair tip).seq u
  let h := ib.add ((i.eqV bud).branch o z₀)
  let m := it.add ((i.eqV tip).branch o z₀)
  let x := jb.add ((j.eqV bud).branch o z₀)
  let y := jt.add ((j.eqV tip).branch o z₀)
  let minor := (m.mul x).sub (h.mul y)
  unfold pivotCell
  apply Realize.cap
  exact u.add (minor.mul bt.inv)

def insert : Realize (((E).pair J).pair J) (direct K) (insertCell z K) := by
  let x := input z K E
  exact cross z K (a := bordered K) (before z K)
    (x.snd.snd.fst.cap (by simp only [Atom.ticks]; omega))
    (x.snd.snd.snd.fst.cap (by simp only [Atom.ticks]; omega))

def delete : Realize (((D).pair J).pair J) (direct K) (stripCell z K) := by
  let f := input z K D
  let a := left z K ((D).pair J) J
  let x := a.fst
  let i := a.snd
  let j := right z K ((D).pair J) J
  let b := x.snd.fst
  let r := x.snd.snd
  let s := (i.eqV b).bnot.both (i.eqV r).bnot
  let t := (j.eqV b).bnot.both (j.eqV r).bnot
  let p := cross z K (a := fun y : DeleteInput W K => y.1)
    (b := fun y => y.2.1) (r := fun y => y.2.2)
    ((x.fst.entry i j).cap (by simp only [Atom.ticks]; omega))
    (f.snd.fst.cap (by simp only [Atom.ticks]; omega))
    (f.snd.snd.cap (by simp only [Atom.ticks]; omega))
  unfold stripCell
  apply Realize.cap
  exact (s.both t).branch p (zero z K (((D).pair J).pair J))

end Realize
end
end FastLDMI.Audit.OverlaySteps
