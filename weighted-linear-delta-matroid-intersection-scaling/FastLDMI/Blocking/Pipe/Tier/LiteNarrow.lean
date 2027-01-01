import FastLDMI.Blocking.Pipe.Tier.LiteCapture

/-! The recorded representation occupies at most the original tick count, including its terminal list. -/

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
theorem narrow_next (w : Zone I X K) {q : Room w.plan.slot}
    (b : Stage ((w.atLive L).slab H) q) (v : TrackList w q (L \ H) hs)
    (s : Sheet (train w μ (.next b v)).stack) (n : Short b μ (train w μ v) s)
    (j : Narrow w μ v (portion b μ (train w μ v) s).2) :
    Narrow w μ (.next b v) s := by
  simp only [Narrow,capture,List.map_cons,List.sum_cons,add_assoc]
  exact (Nat.add_le_add_left j _).trans n

theorem narrow_code (g : Pilot w rq hs) {s : Sheet (engine μ g D).stack}
    (h : Narrow w μ g.body s.2.2)
    (x : Scalar.Causal (engine μ g D).stack (engine μ g D).init bids win bill s) :
    (saved μ g D s).volume ≤ bill.ticks := by
  rw [←x.count]
  exact (Nat.add_assoc ..).le.trans ((Nat.add_le_add
    (List.length_filterMap_le _ _) h).trans (Nat.le_add_left _ s.1.1.length))

theorem retained_base (w : Zone I X K) {q : Room w.plan.slot}
    (a : Layout I q) (μ : List X) (L : Finset I) {msgs : List (Mail X I K)}
    (h : Test (sink w.plan.row w.sources) msgs win bill) :
    ∃ s, Roll (train w μ (.last L a)) msgs win s ∧
      Narrow w μ (.last L a) s ∧
      Packed w (capture w μ (.last L a) s).2 L [] (capture w μ (.last L a) s).1
        (sourceQueue w.plan.row w.sources msgs) := by
  cases h with
  | through x y =>
    obtain ⟨es,t,h⟩ := logExists x
    refine ⟨((es,t),()),mount_roll h (b₀:=⟨Unit,.endpt,()⟩) ⟨_,y⟩,?_,?_⟩
    · change 0 + (es.filterMap _).length ≤ es.length + 0
      simpa using List.length_filterMap_le (terminal w.plan.row w.sources) es
    rw [←h.input,←terminal_list]
    exact .last (initialized w.plan.row w.sources es)

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

