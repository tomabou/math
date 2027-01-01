import FastLDMI.Blocking.Pipe.Scalar.ReadBack

/-! Closed run of prefix location followed by synchronous playback and readback. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

open Control
variable {D : Type} {hs : List (Finset I)} {bids : List (Bid D I K)}
    {μ : List X} {link : Memo.Link X I K} {out : Ending D link} {cap batch limit : ℕ}
    {loads : List Census} {gas : Spool.Bill I} {win : Bool}
local notation "Res" => Resolution D I K
local notation "Bids" => List (Bid D I K)

def postage (μ : List X) (hs : List (Finset I)) (bs : Bids)
    (q : MM.Result (Decision I D)) (s : MM.Result (Sheet (conveyor w μ hs D).stack))
    (r : MM.Result (Res)) :=
  let u := copyBefore q.value.position bs
  let t := stripRun w μ hs s.value
  MM.Result.mk (q.value,r.value)
    (callWith 7+q.cost+fields 2+callWith 2+u.cost+callWith 4+s.cost+
      callWith 4+t.cost+callWith 4+r.cost+formNode 2+produce 1)

def Procedure (μ : List X) (hs : List (Finset I)) (cap batch limit : ℕ) (bs : Bids)
    (z : MM.Result (Decision I D × Res)) :=
  let q := select w μ hs cap batch limit bs
  let u := copyBefore q.value.position bs
  ∃ s, Replay (stackCode w μ hs D) (conveyor w μ hs D).init u.value q.value.answer s ∧
    ∃ r, ReadBack w hs bs (stripRun w μ hs s.value).value r ∧ z = postage w μ hs bs q s r

theorem Procedure.unique {w : Zone I X K} {z z' : MM.Result (Decision I D × Res)}
    (h : Procedure w μ hs cap batch limit bids z)
    (g : Procedure w μ hs cap batch limit bids z') : z = z' := by
  obtain ⟨s,u,r,h,rfl⟩ := h
  obtain ⟨s',v,r',g,rfl⟩ := g
  obtain rfl := Replay.unique _ u v
  obtain rfl := ReadBack.unique h g
  rfl

def playbackWork (W num depth ticks : ℕ) :=
  replayAllowance W (7*depth+3) ticks + ticks*(12000*W) + depth*200+14*num+300

def procedureWork (W names num depth limit batch : ℕ) (gas : Spool.Bill I) :=
  forwardWork W names num depth limit (totalGas batch limit (7*depth+3) gas) +
  playbackWork W num depth gas.ticks

theorem postage_cost (μ : List X) (hs : List (Finset I)) (bs : Bids)
    (q : MM.Result (Decision I D)) (s : MM.Result (Sheet (conveyor w μ hs D).stack))
    {r : MM.Result (Res)}
    (h : ReadBack w hs bs (stripRun w μ hs s.value).value r)
    (v : (stripScript w μ hs D s.value).1.length + (stripScript w μ hs D s.value).2.weight ≤ n)
    (b : s.cost ≤ replayAllowance w.size (7*hs.length+3) n) :
    (postage w μ hs bs q s r).cost ≤ q.cost + playbackWork w.size bs.length hs.length n := by
  have a := copy_time bs q.value.position
  have d := stripRun_spec w μ hs s.value
  have k := ReadBack.cost h
  rw [d.1] at k
  have p := Nat.mul_le_mul_right (12000*w.size) v
  have := d.2
  simp only [postage,playbackWork]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
