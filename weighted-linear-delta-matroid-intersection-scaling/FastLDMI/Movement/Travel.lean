import FastLDMI.Movement.Select

/-! # Only the measured width and the chosen branch are used -/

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

variable [Fintype V]

def travel {T W : Type} [DecidableEq W] (v : Axis V) (β : MM.Bank)
    (mate : V → V) (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :
    Log V T W K (Pair V K) :=
  let d := run stages (v.len,u)
  let j := width d.value d.value
  let z := select (T:=T) (W:=W) v β j.value mate owner F t c u x
  ⟨z.value,basic ([.load] ++ d.events ++ [.load,.load,.jump] ++ j.events ++
    [.jump,.store,.load,.literal,.index,.store,.jump]) ++ z.path ++
    basic [.jump,.store]⟩

theorem travel_fits (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (c u : ℤ) (x : Store V K) :
    (travel (T:=T) (W:=W) v β mate owner F t c u x).projects
      (Epoch.travel v β mate owner F t c u x) strip := by
  obtain ⟨a,b⟩ := stages_fits v.len u
  obtain ⟨d,e⟩ := width_fits (Epoch.stages v.len u) (Epoch.stages v.len u)
  have r := select_implements (T:=T) (W:=W) v β
    (Flight.lookup (Epoch.stages v.len u) (Epoch.stages v.len u)).value mate owner F t c u x
  unfold Log.projects
  rw [travel,Epoch.travel]
  dsimp only
  rw [a,d]
  refine ⟨r.1,?_⟩
  dsimp only [Log.bill] at r ⊢
  rw [show Arms.Dag.steps _ = 80 from rfl]
  simp only [units_append,units_basic,List.length_append,List.length_cons,List.length_nil,r.2]
  omega

end
end FastLDMI.Movement
