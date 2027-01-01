import FastLDMI.HI.Code.Open

/-! # Coalescing branches with distinct exits -/
set_option maxHeartbeats 900000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

abbrev Merge (T I R K : Type) :=
  Session T I R K × V T I R × V T I R × V T I R × Finset (V T I R)

local notation "W" => V T I R
local notation "N" => size T I R
local notation "A" => Merge T I R K

def flat (p : A) : Update T I R K :=
  let B := p.1.board
  let d := p.1.round
  let u := p.2.1
  let v := p.2.2.1
  let c := p.2.2.2.1
  let X := p.2.2.2.2
  let e := B.owner c
  ((B,d),(B.matrix,B.announce d X,B.combine u v X),(B.seen,B.used),
    ((B.block e ∪ B.span X,X),X,∅),(e,B.parent e),(c,c),B.parent)

def flatCost (p : A) := 4000*(N+N*p.2.2.2.2.card)

def flatPlan : Plan z K (fun p : A => flat K p) (fun p => flatCost K p) := by
  let p := Cell.input z K A
  let s := p.fst
  let u := p.snd.fst
  let v := p.snd.snd.fst
  let c := p.snd.snd.snd.fst
  let x := p.snd.snd.snd.snd
  let b := s.use .board
  let d := s.use .round
  let e := b.owner c
  let high := (b.pair (d.pair x)).plan.seq (announce z K)
  let masks := (b.pair (u.pair (v.pair x))).plan.seq (combine z K)
  let holding := (b.pair e).plan.seq (block z K)
  let reach := (b.pair x).plan.seq (span z K)
  let H := holding.unite reach .vertex
  let Y := empty z K A .vertex
  let data := (b.use .table).plan.pair (high.pair masks)
  let sets := ((b.use .seen).pair (b.use .used)).plan
  let marked := (H.pair x.plan).pair (x.plan.pair Y)
  let endAt := (e.pair (b.parent e)).pair ((c.pair c).pair (b.use .parent))
  let args := (b.pair d).plan.pair (data.pair (sets.pair (marked.pair endAt.plan)))
  apply args.fit
  · intro x; rfl
  intro x
  have pos : 0 < N := size.pos
  simp only [Atom.ticks,id_eq,flatCost]
  omega

def flatReady (p : A) :=
  let x := flat K p
  p.1.publish (issue K x) p.2.1 x.2.2.2.2.1.1 x.2.2.2.1.1.1

def flatTime (p : A) := flatCost K p + commitTime z K p.1 (flat K p) + 20

def coalesce : Plan z K (fun p : A => flatReady K p) (flatTime z K) := by
  let p := Cell.input z K A
  let args := p.fst.plan.pair (p.snd.fst.plan.pair (flatPlan z K))
  apply (args.seq (commit z K)).fit
  · intro x; rfl
  intro x
  simp only [Atom.ticks,id_eq,flatTime]
  omega

variable {K z} {s : Session T I R K} {M : Mat (Axes T I) K}
    {c g u v : V T I R} {P Q : Finset (V T I R)}

omit [DecidableEq K] in
theorem flat_bound (ok : Good z M s) (bound : s.round < N)
    (h : Joint s.board s.round u v c g P Q) (ne : c ≠ g) :
    let p : A := (s,u,v,c,P ∪ Q)
    flatTime z K p ≤ 50000*(N + N*s.growth (inl (flatReady K p))) := by
  let p : A := (s,u,v,c,P ∪ Q)
  have layout := h.flat_layout ne ok.small
  have valid : Released K (flat K p) := layout
  have cst : commitTime z K s (flat K p) ≤ 40000*N :=
    commit_bound valid bound ok
  have cost : s.growth (inl (flatReady K p)) = (P ∪ Q).card := by
    exact layout.count.trans (by simp)
  change 4000*(N+N*(P∪Q).card) + commitTime z K s (flat K p) + 20 ≤
    50000*(N + N*s.growth (inl (flatReady K p)))
  rw [cost]
  have pos : 0 < N := size.pos
  omega

end FastLDMI.HI.Code
