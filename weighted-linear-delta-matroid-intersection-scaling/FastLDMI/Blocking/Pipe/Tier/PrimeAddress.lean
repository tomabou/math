import FastLDMI.Blocking.Pipe.Tier.PrimeInstaller

/-! The public tags of a stage come from its installed listed-bit array. Packet addressing uses that array directly. -/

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
def tag (w : Zone I X K) (v : Seed I X K) (a : X) :=
  if a ∈ (tape v.desk.1.2).listed then a else w.ports.copyTag a

def pack (w : Zone I X K) (v : Seed I X K) (m : Mail X I K) : Result (Packet I X K) :=
  let a := match m.tag with
    | some a => tag w v a
    | none => w.ports.serial (min m.number w.dex.len)
  let b := tag w v m.anchor
  ⟨⟨a,b,m.x,m.y⟩,localOps 15 5 5+arith1⟩

def accept (b : Stage w rq) (v : Seed I X K) :
    Option (Mail X I K) → Result (Output I (Packet I X K) (Option (Mail X I K)))
  | none => ⟨none,localOps 1 1 1⟩
  | some m =>
    let z := b.support m.x
    let t := pack w v m
    let e := if z.value = false then pause else Pulse.mk (some t.value) none false
    ⟨some (e,none),callWith 2+z.cost+callWith 2+t.cost+localOps 7 2 10⟩

theorem Installed.tag_eq (j : Installed (use w 0) rq μ c) :
    tag w c = w.ports.rename w.plan w.T := by
  funext a
  rw [tag,j.listed]
  rfl

theorem Installed.pack_eq (j : Installed (use w 0) rq μ c) :
    pack w c = repost w := by
  funext x
  rw [pack,j.tag_eq]
  rfl

theorem Installed.accept_eq (j : Installed (use w 0) rq μ c) (b : Stage w rq) :
    accept b c = acceptMail b := by
  funext x
  cases x with
  | none => rfl
  | some => rw [accept,j.pack_eq];rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

