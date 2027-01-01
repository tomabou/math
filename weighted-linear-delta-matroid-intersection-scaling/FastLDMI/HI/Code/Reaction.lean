import FastLDMI.HI.Code.Contract

/-! # Dispatch and charged execution of one complete action -/
set_option maxHeartbeats 1000000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "S" => Session T I R K
local notation "N" => size T I R
local notation "Q" => Choice T I R
local notation "J" => S × Option Q

def reactTime (p : J) := 30000*N +
  match p.2 with
  | none => 200*(1+p.1.log.length)
  | some (u,inl i) => discoverTime z K (p.1,u,i)
  | some (u,inr v) =>
    let r := p.1.board.climb (2*z.axis.len+1) u v
    contractTime z K (p.1,u,v,r.c,r.g,r.left,r.right)

def react : Plan z K (fun p : J => z.react p.1 p.2) (reactTime z K) := by
  let p := Cell.input z K (J)
  let miss := p.fst.plan.seq (clock z K) |>.use (.inL (B := Victory T I))
  let x := Cell.input z K ((J) × Q)
  let a := x.fst.fst.first I
  let i := Cell.right z K ((J) × Q) I
  let fresh := (a.pair ((x.snd.fst.first I).pair i)).plan.seq (discover z K)
  let s := x.fst.fst.first W
  let u := x.snd.fst.first W
  let v := Cell.right z K ((J) × Q) W
  let trail := ((s.use .board).pair (u.pair v)).plan.seq (climb z K)
  let old := (s.plan.pair (u.plan.pair (v.plan.pair trail))).seq (contract z K)
  let hit := x.snd.snd.plan.cases fresh old
  apply (p.snd.plan.option miss hit).fit
  · rintro ⟨s,_|⟨u,i|v⟩⟩ <;> rfl
  have pos : 0 < N := size.pos
  rintro ⟨s,_|⟨u,i|v⟩⟩ <;>
    simp only [reactTime,id_eq,Atom.ticks,←Nat.add_assoc] <;> ring_nf <;> omega

def stepTime (s : S) := scanTime z K s + reactTime z K (s,z.scan s) + 10

def step : Plan z K z.step (stepTime z K) := by
  apply ((scan z K).letIn (react z K)).cap
  intro x
  simp only [stepTime,id_eq]
  omega

variable {z K} {M : Mat (Axes T I) K} {s : Session T I R K}
    {q : Option (Choice T I R)}

theorem react_bound (ok : Good z M s) (bound : s.round < N)
    (room : 2 * Fintype.card I < Fintype.card R) (hit : Examined s q) :
    reactTime z K (s,q) ≤ 1300000*(N+N*s.growth (z.react s q)) := by
  rcases q with _|⟨u,i|v⟩
  · simp only [reactTime]
    have := ok.length
    have : Fintype.card I < N := size.real
    ring_nf; omega
  · simp only [reactTime]
    have := discover_bound ok bound room hit.2
    omega
  simp only [reactTime,Schedule.react,Axis.length_eq]
  have h : Encounter s.board s.round u v := hit.2
  have := contract_bound ok bound room h (ok.trees.toForest.climb h.lhs h.rhs)
  omega

theorem step_bound (ok : Good z M s) (bound : s.round < N)
    (room : 2 * Fintype.card I < Fintype.card R) :
    stepTime z K s ≤ 1500000*s.effort (z.scan s) (z.step s) := by
  have a := scan_bound ok bound
  have b := react_bound ok bound room ok.examined
  have pos : 0 < N := size.pos
  simp only [stepTime,Session.effort,Schedule.step]
  omega

end FastLDMI.HI.Code
