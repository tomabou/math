import FastLDMI.Blocking.Pipe.Scalar.Procedure

/-! Determinism, termination and event-sensitive bounds for every admissible period. -/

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

structure Obtained (W names num depth batch limit : ℕ) (bill : Spool.Bill I)
    (out : Ending D link) (z : MM.Result (Decision I D × Res)) : Prop where
  answer : z.value.2 = reportEnding out
  fetched : bill.columns ⊆ z.value.1.cache
  runs : z.value.1.record.length ≤ searches num
  volume : ∀ l ∈ z.value.1.record, Regulated batch limit (7*depth+3)
    (totalGas batch limit (7*depth+3) bill) l
  time : z.cost ≤ procedureWork W names num depth limit batch bill

theorem procedure_spec
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs link)
    (v : Palette w.matrix w.sources w.live w.plan.base)
    (l : Sockets w.plan μ w.ports cap) (p : Stamps μ bids.length w.stamp)
    (e : 0 < limit) (batch : ℕ)
    (n : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (s : Scan w.plan.row w.sources w.live w.stamp link link.first w.plan.base bids out)
    (t : Timed w.flag w.plan w.matrix w.sources w.live μ w.ports cap hs w.stamp
      bids out loads gas) :
    ∃ z, Procedure w μ hs cap batch limit bids z ∧
      Obtained w.size w.dia.len bids.length hs.length batch limit gas out z := by
  let q := select w μ hs cap batch limit bids
  have m := select_spec w t s g n batch e
  have i : (copyBefore q.value.position bids).value = taken out := by
    rw [copy_value]
    dsimp only [q]
    rw [m.position]
    simpa only [cutoff,taken_length] using cutoff_take t.passes
  obtain ⟨y,b,h,u,pr⟩ := replay_correct w g v l p n s t
  obtain ⟨r,k,c⟩ := ReadBack.completes h
  have f : Replay (stackCode w μ hs D) (conveyor w μ hs D).init
      (copyBefore q.value.position bids).value q.value.answer y := by
    rw [i,show q.value.answer = out.winner.isSome from m.answer]
    exact b
  have d : ReadBack w hs bids (stripRun w μ hs y.value).value r := by
    rw [(stripRun_spec w μ hs y.value).1];exact k
  refine ⟨_,⟨y,f,r,d,rfl⟩,c,m.fetched,m.runs,m.volume,?_⟩
  exact (postage_cost w μ hs bids q y d u pr).trans (Nat.add_le_add_right m.time _)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
