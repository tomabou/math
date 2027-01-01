import FastLDMI.Movement.Travel

/-! # Computing both masks and the input store before traveling -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false
variable {A B C D V W T I K : Type}
open Gliding
variable [DecidableEq W]
open Arbor Polar Motion
open Evaluation
variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] [DecidableEq K]
open Distance Numeric
variable [DecidableEq V]

def markArgs : List Steps.Event :=
  [.jump,.store,.load,.load,.load,.load,.load,.load,.load,.load,.load,.store,.store,.store,.store]

def liftArgs : List Steps.Event :=
  [.jump,.store,.load,.load,.load,.load,.load,.jump]

def travelArgs : List Steps.Event :=
  [.jump,.store,.load,.load,.load,.load,.load,.load,.load,.load,.literal,.load,.load,.jump]

/-- Call arguments are the actual results of array loops and of the finite
microprogram interpreter. There is no oracle argument for any of them. -/
def launch (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (F : Finset W) (u : ℤ) :
    Log (Axes T I) T W K (Pair (Axes T I) K) :=
  let m := invoke (Distance.Program.partners v K Unit) ()
  let a := invoke (Distance.Program.mark t₀ w v K) (f.tree,B.pos,t,F)
  let r := full v
  let j := liftAll v f.tree t u
  let y := travel (T:=T) (W:=W) v β m.value f.bank.owner r.value a.value 0 u j.value
  ⟨y.value,basic ([.load,.literal] ++ m.events ++
    markArgs ++
    a.events ++ [.jump,.store,.load,.jump] ++ r.events ++
    liftArgs ++ j.events ++
    travelArgs) ++
    y.path ++ basic [.jump,.store]⟩

end
end FastLDMI.Movement
