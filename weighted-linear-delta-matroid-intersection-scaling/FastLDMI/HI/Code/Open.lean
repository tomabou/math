import FastLDMI.HI.Code.Birth

/-! # Cost of immediate insertion at the first nonzero entry -/
set_option maxHeartbeats 1200000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "P" => Birth T I R K

def openCost (x : P) := 200000*(N + N*(insDirty K (newMatrix K x)).card)

def openPlan : Plan z K (fun p : P => birth K p) (fun p => openCost K p) := by
  let p := Cell.input z K P
  let s := p.fst
  let b := s.use .board
  let c := p.snd.fst
  let i := p.snd.snd.fst
  let j := p.snd.snd.snd.fst
  let g := p.snd.snd.snd.snd.fst
  let u := p.snd.snd.snd.snd.snd
  let bud := j.asBud
  let tip := j.asTip
  let A := u.plan.seq (singleton z K .vertex)
  let X := g.plan.insert A .vertex
  let H := bud.plan.insert (tip.plan.insert X .vertex) .vertex
  let tail := bud.pair (tip.pair (c.pair g))
  let M := ((b.use .table).plan.pair (X.pair tail.plan)).seq (insertMatrix z K)
  let seen := i.plan.insert (b.use .seen).plan .real
  let used := j.plan.insert (b.use .used).plan .reserve
  let Y := tip.plan.seq (singleton z K .vertex)
  let parents := Plan.tab .vertex (c.first W)
  let base := (b.pair (s.use .round)).plan
  let frame := M.pair ((labelPlan z K).pair (newMaskPlan z K))
  let info := (H.pair A).pair (X.pair Y)
  let endAt := (bud.pair c).plan.pair ((c.pair u).plan.pair parents)
  let args := base.pair (frame.pair ((seen.pair used).pair (info.pair endAt)))
  apply args.fit
  · intro x; rfl
  intro x
  have n : z.axis.len < N := by rw [axis_len]; exact size.support
  simp only [Atom.ticks,id_eq,Lane.axis,openCost,newMatrix,HI.bud,HI.tip]
  omega

def openReady (p : P) :=
  let s := p.1
  let b := birth K p
  s.publish (issue K b) p.2.1 b.2.2.2.2.1.1 b.2.2.2.1.1.1

def openTime (p : P) := openCost K p + commitTime z K p.1 (birth K p) + 20

def openDouble : Plan z K (fun p : P => openReady K p) (openTime z K) := by
  let p := Cell.input z K P
  let args := p.fst.plan.pair (p.snd.fst.plan.pair (openPlan z K))
  apply (args.seq (commit z K)).fit
  · intro x; rfl
  intro x
  simp only [Atom.ticks,id_eq,openTime]
  omega

variable {K z} {s : Session T I R K} {M : Mat (Axes T I) K}
    {i : I} {j : R} {c g u : V T I R}

theorem open_bound (ok : Good z M s) (bound : s.round < N)
    (h : Visit s.board s.round i c g u) (fresh : j ∉ s.board.used) :
    openTime z K (s,c,i,j,g,u) ≤ 1100000*N := by
  let p : P := (s,c,i,j,g,u)
  have valid : Released K (birth K p) := h.double_layout fresh
  have cst : commitTime z K s (birth K p) ≤ 40000*N :=
    commit_bound valid bound ok
  have cards : (insDirty K (newMatrix K p)).card ≤ ({g,u} : Finset W).card + 2 :=
    (h.double_raised fresh).patch.rows
  have pair : ({g,u} : Finset W).card ≤ 2 := (card_insert_le ..).trans (by simp)
  have small : (insDirty K (newMatrix K p)).card ≤ 4 := by omega
  have := Nat.mul_le_mul_left N small
  have pos : 0 < N := size.pos
  change 200000*(N+N*(insDirty K (newMatrix K p)).card) + commitTime z K s (birth K p) + 20 ≤ _
  omega

end FastLDMI.HI.Code
