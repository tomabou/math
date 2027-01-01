import FastLDMI.Blocking.Pipe.Tier.LiteRecovered

/-! Packet failure masks are genuine dye sets at their own level. A nested prefix certificate lifts them to the original live set. -/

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
theorem prefix_chain (a : Prefix A S L U) (b : Prefix A S U H) : Prefix A S L H := by
  refine ⟨b.sub.trans a.sub,b.start,?_⟩
  intro i m j n
  obtain ⟨x,y⟩ := mem_sdiff.mp n
  by_cases z : j ∈ U
  · exact b.cut i m _ (mem_sdiff.mpr ⟨z,y⟩)
  exact a.cut i (sdiff_subset_sdiff b.sub Subset.rfl m) _ (mem_sdiff.mpr ⟨x,z⟩)

theorem true_loss {qs : List (Packet I X K)} {ys : List (Arrival X I K Y)}
    (e : List.Forall₂ (Answered A S L H) qs ys)
    (h : Pipe.Reply.loss U ∈ ys.map Arrival.reply) :
    ∃ p, Dye A S L U p := by
  induction e with
  | nil => contradiction
  | cons a e ih =>
    rw [List.map_cons,List.mem_cons] at h
    rcases h with x|h
    · have y := a.1
      rw [←x] at y
      obtain ⟨p,u,_⟩ := y.2
      exact ⟨p,u⟩
    exact ih h

theorem masks (a : Seeded A S L c cap μ)
    (v : SoundSink A S (L \ c.H) ln.sink)
    (z : Memo.Shipment A S L U c μ π width ln result R₀ win rs₀ ans₀)
    (h : 2 * U.card + width ≤ cap) (W : Finset I)
    (u : Pipe.Reply.loss W ∈ rs₀.map Arrival.reply) :
    ∃ p, Dye A S L W p := by
  have x := z.input
  have b := x.budget.trans h
  have t := a.start (okay:=fun _ : ln.Queue => True) (y₀:=ln.first) trivial
  have n := a.ready (A:=A) (y₀:=ln.first) ((card_le_card labels_mono).trans b)
  exact true_loss (z.ran.settled v.logged t x.consistent n b).right u

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

