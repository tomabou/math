import FastLDMI.HI.Code.Flat

/-! # Insertion of a new reserve pair at a common exit

The cost is linear per newly labelled vertex. In particular every
refreshed row lies in the newly assigned set or at a fresh endpoint.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

abbrev Binding (T I R K : Type) := Merge T I R K × V T I R × R

local notation "W" => V T I R
local notation "N" => size T I R
local notation "A" => Binding T I R K

def ties (p : A) : BorderInput W K :=
  let B := p.1.1.board
  let j := p.2.2
  (B.matrix,B.span p.1.2.2.2.2,bud j,tip j,p.1.2.2.2.1,p.2.1)

def tied (p : A) : Update T I R K :=
  let B := p.1.1.board
  let d := p.1.1.round
  let u := p.1.2.1
  let v := p.1.2.2.1
  let c := p.1.2.2.2.1
  let X := p.1.2.2.2.2
  let f := p.2.1
  let j := p.2.2
  let H := B.span X
  let M := insertPair B.matrix H (bud j) (tip j) c f
  let l := fun i => if i = tip j then B.level c else B.announce d X i
  let m := fun i => if i = tip j then B.mask c else B.combine u v X i
  ((B,d),(M,l,m),(B.seen,insert j B.used),
    ((insert (bud j) (insert (tip j) H),X.erase f),X,{tip j}),(bud j,c),(c,f),B.parent)

def tieCost (p : A) := 200000*(N+N*p.1.2.2.2.2.card+N*(insDirty K (ties K p)).card)

def tiePlan : Plan z K (fun p : A => tied K p) (fun p => tieCost K p) := by
  let p := Cell.input z K A
  let s := p.fst.fst
  let u := p.fst.snd.fst
  let v := p.fst.snd.snd.fst
  let c := p.fst.snd.snd.snd.fst
  let x := p.fst.snd.snd.snd.snd
  let f := p.snd.fst
  let j := p.snd.snd
  let bud := j.asBud
  let tip := j.asTip
  let b := s.use .board
  let d := s.use .round
  let high := (b.pair (d.pair x)).plan.seq (announce z K)
  let masks := (b.pair (u.pair (v.pair x))).plan.seq (combine z K)
  let l := (high.pair (tip.pair (b.level c)).plan).seq (overwrite z K .number)
  let m := (masks.pair (tip.pair (b.mask c)).plan).seq (overwrite z K .mask)
  let reach := (b.pair x).plan.seq (span z K)
  let H := bud.plan.insert (tip.plan.insert reach .vertex) .vertex
  let Y := tip.plan.seq (singleton z K .vertex)
  let tail := bud.pair (tip.pair (c.pair f))
  let M := ((b.use .table).plan.pair (reach.pair tail.plan)).seq (insertMatrix z K)
  let data := M.pair (l.pair m)
  let sets := (b.use .seen).plan.pair (j.plan.insert (b.use .used).plan .reserve)
  let marked := (H.pair (x.plan.erase f.plan .vertex)).pair (x.plan.pair Y)
  let endAt := (bud.pair c).pair ((c.pair f).pair (b.use .parent))
  let args := (b.pair d).plan.pair (data.pair (sets.pair (marked.pair endAt.plan)))
  apply args.fit
  · intro x; rfl
  intro x
  have pos : 0 < N := size.pos
  simp only [Atom.ticks,id_eq,tieCost,ties,HI.bud,HI.tip]
  omega

def tieReady (p : A) :=
  let x := tied K p
  p.1.1.publish (issue K x) p.1.2.1 x.2.2.2.2.1.1 x.2.2.2.1.1.1

def tieTime (p : A) := tieCost K p + commitTime z K p.1.1 (tied K p) + 20

def attach : Plan z K (fun p : A => tieReady K p) (tieTime z K) := by
  let p := Cell.input z K A
  let args := p.fst.fst.plan.pair (p.fst.snd.fst.plan.pair (tiePlan z K))
  apply (args.seq (commit z K)).fit
  · intro x; rfl
  intro x
  simp only [Atom.ticks,id_eq,tieTime]
  omega

variable {K z} {s : Session T I R K} {M : Mat (Axes T I) K}
    {c u v f : V T I R} {P Q : Finset (V T I R)} {j : R}

theorem tie_bound (ok : Good z M s) (bound : s.round < N)
    (h : Joint s.board s.round u v c c P Q) (fresh : j ∉ s.board.used)
    (hf : f ∈ P) (pf : s.board.parent f = c) :
    let p : A := ((s,u,v,c,P ∪ Q),f,j)
    tieTime z K p ≤ 1000000*(N + N*s.growth (inl (tieReady K p))) := by
  let p : A := ((s,u,v,c,P ∪ Q),f,j)
  have layout := h.tie_layout fresh ok.small f
  have valid : Released K (tied K p) := layout
  have cst : commitTime z K s (tied K p) ≤ 40000*N :=
    commit_bound valid bound ok
  have cost : s.growth (inl (tieReady K p)) = (P ∪ Q).card + 1 := by
    exact layout.count.trans (by simp)
  have small : (insDirty K (ties K p)).card ≤ (P ∪ Q).card + 2 :=
    (h.tie_patch fresh hf pf).rows
  have bd := Nat.mul_le_mul_left N small
  rw [mul_add] at bd
  change 200000*(N+N*(P∪Q).card+N*(insDirty K (ties K p)).card) +
    commitTime z K s (tied K p) + 20 ≤ 1000000*(N + N*s.growth (inl (tieReady K p)))
  rw [cost,mul_add N]
  have pos : 0 < N := size.pos
  omega

end FastLDMI.HI.Code
