import FastLDMI.Movement.Launch

/-! # Correspondence for one launch, including all array programs -/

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

theorem launch_fits (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (F : Finset W) (u : ℤ) :
    (launch t₀ w v β B f t F u).projects (Ferry.launch t₀ w v β B f t F u) strip := by
  obtain ⟨m,cm⟩ := invoke_exact (Distance.Program.partners v K Unit) ()
  obtain ⟨a,ca⟩ := invoke_exact (Distance.Program.mark t₀ w v K) (f.tree,B.pos,t,F)
  obtain ⟨r,cr⟩ := full_exact v
  obtain ⟨j,cj⟩ := liftAll_fits v f.tree t u
  obtain ⟨y,cy⟩ := travel_fits (T:=T) (W:=W) v β
    (Pulse.eval (Distance.Program.partners v K Unit) ()).val f.bank.owner
    (Pulse.mask v (fun _ => Pulse.ref true)).val
    (Pulse.eval (Distance.Program.mark t₀ w v K) (f.tree,B.pos,t,F)).val 0 u
    (Ferry.liftAll v f.tree t u).value
  unfold Log.projects
  rw [launch,Ferry.launch]
  dsimp only
  rw [m,a,r,j]
  refine ⟨y,?_⟩
  dsimp only [Log.bill] at cy ⊢
  rw [show Arms.Dag.steps _ = 80 from rfl]
  simp only [units_append,units_basic,List.length_append,List.length_cons,List.length_nil,
    cm,ca,cr,markArgs,liftArgs,travelArgs]
  omega

end
end FastLDMI.Movement
