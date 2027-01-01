import FastLDMI.Blocking.Pipe.Tier.PrimeAddress

/-! Replace all four invoice operations by lookups in the seed array. The message reader also uses the bit table for public names. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Supplied

open Station Hardware
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

variable {c : Seed I X K} {ss : List (Seed I X K)}
set_option synthInstance.maxSize 2200
def listenTags (area : Domain I)
    (read : Option (Mail X I K) → Result (Output I (Packet I X K) (Option (Mail X I K)))) :
    Chip I K (Cable.bare I (Envelope X I K)) (Cable.bare I (Packet I X K)) where
  State := Option (Mail X I K)
  Note := Bool
  bank _ := 0
  poll _ s :=
    let y := read s
    let l := match y.value with
      | none => []
      | some (e,_) => (some e.message.isSome).toList
    ⟨(relayOut id id y.value,l),y.cost⟩
  take m s x :=
    let p := unwrap area m x
    let r := receive s p
    ⟨(r.value,[]),r.cost⟩

def lastRelease (b : Stage w rq) (bill : Mail X I K → Option I) :
    Chip I K (Cable.bare I (Dispatch X I K)) (Cable.bare I (Envelope X I K)) where
  State := Option (Envelope X I K)
  Note := Unit
  bank _ := 0
  poll _ u := match u with
    | none => ⟨(none,[]),localOps 1 1 1⟩
    | some x => ⟨(some (⟨some x,bill x.body,false⟩,none),[]),
        invoiceTime+localOps 5 1 10⟩
  take M _ z :=
    let a := hand (readAt b 0) M z
    ⟨(some a.value,[]),a.cost⟩

def through {Y : Type} (f : Y → Option I) :
    Chip I K (Cable.bare I Y) (Cable.bare I Y) :=
  feeder _ _ f id

theorem Installed.listen_eq (j : Installed (use w 0) rq μ c) (b : Stage w rq) :
    listenTags b.area (accept b c) =
      (listen b.toLayout w.matrix (reader b) (flags ..)).plain := by
  rw [j.accept_eq b]
  simp only [listenTags,listen,Chip.plain,adapt,reader,routine,flags]
  congr 1
  funext m s
  cases h : (acceptMail b s).value <;> rfl

theorem Installed.release_eq (j : Installed (use w 0) rq μ c) (b : Stage w rq) :
    lastRelease b (second c) = (postTwo b).plain := by
  rw [j.backward]
  rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

