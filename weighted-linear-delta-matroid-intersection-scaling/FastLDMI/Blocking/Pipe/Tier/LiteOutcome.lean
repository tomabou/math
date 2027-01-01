import FastLDMI.Blocking.Pipe.Tier.LiteRoute

/-! Correctness and CPU bound for one marked period, including the fresh table used by replay. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}


variable {π : Ports X} {width quota : ℕ} {R₀ Z₀ : Finset I}
    {result : Journal X (Receiver X I K ln.Queue) I K}
    {ans₀ : Arrival X I K ln.Queue} {rs₀ : List (Arrival X I K ln.Queue)}
    {first last : ln.Queue} {out₀ out₁ : List (Reply I K)}
    {strip : Sheet lower.stack} {out : Ending D ln} {loads : List Census}
structure Retention (w : Zone I X K) (q : Room w.plan.slot)
    (hs : List (Finset I)) (bs : List (Bid D I K)) (limit : ℕ)
    (out : Ending D ln) (b : Spool.Bill I) (z : Artifact D I X K) : Prop where
  success : Obtained w hs bs z.value.2 (reportEnding out)
  short : z.value.2.volume ≤ b.ticks
  calls : z.value.1.record.length ≤ searches bs.length
  fresh : Numeric.FreshFinal z.value.1
  ledger : ∀ l ∈ z.value.1.record, Regulated q.interval limit (7*hs.length+3)
    (totalGas q.interval limit (7*hs.length+3) b) l
  time : z.cost ≤ computation w q bs.length hs.length limit
    (totalGas q.interval limit (7*hs.length+3) b) b

theorem produce_spec (u : Pilot w rq hs)
    (t : Timed w.flag w.plan w.matrix w.sources w.live μ w.ports cap hs w.stamp
      bids out loads bill)
    (s : Scan w.plan.row w.sources w.live w.stamp ln ln.first w.plan.base bids out)
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs ln)
    (v : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (j : Test (lead w.flag w.matrix w.sources w.plan μ w.ports w.live hs w.stamp)
      (taken out) out.winner.isSome (markTime bill n))
    (z : n ≤ serialBudget (out.volume (w.live \ w.sources) w.plan.base hs.length))
    (p : Palette w.matrix w.sources w.live w.plan.base)
    (l : Sockets w.plan μ w.ports cap) (k : Stamps μ bids.length w.stamp)
    (e : 0 < limit) :
    ∃ y, Produce μ u cap limit bids y ∧ Retention w rq hs bids limit out (markTime bill n) y := by
  let m := search μ u cap limit bids
  have x := search_spec u t s g v j z e
  have f := freshSearch μ u cap limit bids
  have i : (copyBefore m.value.position bids).value = taken out := by
    rw [copy_value]
    dsimp only [m]
    rw [x.position]
    simpa only [cutoff,taken_length] using cutoff_take t.passes
  obtain ⟨a,c,h,b⟩ := exact_result u p l k v g s j
  have sec : Secured μ u (account μ u m.value.record).value
      (copyBefore m.value.position bids).value m.value.answer (writeOut μ u D a) := by
    rw [i,show m.value.answer = out.winner.isSome from x.answer]
    exact ⟨_,_,c,fun i v => paid_cache μ u f i (x.fetched v),rfl⟩
  refine ⟨_,⟨_,sec,rfl⟩,b,h,x.runs,f,x.volume,?_⟩
  have r := account_time μ u e x.volume
  have a₁ := x.time
  have a₂ := copy_time bids m.value.position
  have a₃ := playback_bound u D c
  have a₄ := boot_time μ u D
  have a₅ := Nat.mul_le_mul_right
    (trialBudget w rq hs.length limit (totalGas rq.interval limit (7*hs.length+3)
      (markTime bill n))) x.runs
  simp only [complete,computation,m] at a₂ ⊢
  omega

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

