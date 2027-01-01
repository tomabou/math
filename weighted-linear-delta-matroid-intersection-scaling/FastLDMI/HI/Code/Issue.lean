import FastLDMI.HI.Code.Climb

/-!
# A common release operation for all mutations

The changed data, masks, order keys, and old references are passed
in a tuple of fixed length. Only rank computation has nonuniform
cost in this part of the code.
-/
set_option maxHeartbeats 1500000
namespace FastLDMI.HI.Code
open LDMI Finset Sum

variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "D" => Board T I R K
local notation "N" => size T I R

abbrev Update (T I R K : Type) :=
  let U := V T I R
  (Board T I R K × ℕ) × (Mat U K × (U → ℕ) × (U → Finset I)) ×
  (Finset I × Finset R) × ((Finset U × Finset U) × Finset U × Finset U) ×
  (U × U) × (U × U) × (U → U)

local notation "P" => Update T I R K

def issue (p : P) :=
  let b := p.1.1
  let d := p.1.2
  let v := p.2.1
  let s := p.2.2.1
  let l := p.2.2.2.1
  let a := p.2.2.2.2
  b.issue d v.1 v.2.1 v.2.2 s.1 s.2 l.1.1 l.1.2 l.2.1 l.2.2 a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2

def shuffle (p : P) : Placement W :=
  let l := p.2.2.2.1
  let a := p.2.2.2.2
  (p.1.1.rank,p.2.1.2.1,p.1.2,p.1.1.assigned ∪ l.1.1.erase a.1.1,
    l.2.1,l.2.2,a.2.1.1,a.2.1.2,a.2.2)

def issuePlan : Plan z K (issue K)
    (fun x => 3000*N + placeTime z (shuffle K x)) := by
  let p := Cell.input z K P
  let b := p.fst.fst
  let d := p.fst.snd
  let v := p.snd.fst
  let s := p.snd.snd.fst
  let l := p.snd.snd.snd.fst
  let a := p.snd.snd.snd.snd
  let e := a.fst.fst
  let parent := a.fst.snd
  let H := l.fst.fst
  let assigned := (b.use .assigned).plan.unite (H.plan.erase e.plan .vertex) .vertex
  let active := (b.use .active).plan.unite l.fst.snd.plan .vertex
  let tail := l.snd.fst.pair (l.snd.snd.pair (a.snd.fst.fst.pair (a.snd.fst.snd.pair a.snd.snd)))
  let keys := (b.use .ranks).plan.pair (v.snd.fst.plan.pair
    (d.plan.pair (assigned.pair tail.plan)))
  let rank := keys.seq (orderKeys z K)
  let frame := (v.fst.plan.pair (rank.pair v.snd.plan)).use .makeFrame
  let i := Cell.right z K P W
  let own := ((H.first W).hasV i).branch (e.first W) ((b.first W).owner i)
  let par := (i.eqV (e.first W)).branch (parent.first W) ((b.first W).parent i)
  let owner := Plan.tab .vertex (own.cap (m := 300) (by simp only [Atom.ticks]; omega))
  let back := Plan.tab .vertex (par.cap (m := 300) (by simp only [Atom.ticks]; omega))
  let out := frame.pair (s.snd.plan.pair (s.fst.plan.pair (assigned.pair
    (active.pair (owner.pair back)))))
  apply (out.use .makeBoard).cap
  intro x
  simp only [Atom.ticks,axis_len,Lane.axis,shuffle,id_eq,size]
  omega

end FastLDMI.HI.Code
