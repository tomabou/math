import FastLDMI.Movement.Loop
import FastLDMI.Window.Ferry.Launch

/-! # The signed update at each port of the array -/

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

def getInt : Code ((V → ℤ) × V) ℤ :=
  .read (.var (.left .here)) (.var (.right .here))

def liftOne (t : Finset T) (u : ℤ) (q : Axes T I → ℤ) (i : Axes T I) : Evaluation ℤ :=
  (run getInt (q,i)).compose fun k =>
    Evaluation.either ⟨i,[]⟩ (fun j =>
      (run inside (t,j)).compose fun b =>
        Evaluation.cond ⟨b,[.load]⟩
          (fun _ => ⟨k,[.load]⟩) (fun _ => ⟨k+u,[.load,.load,.arithmetic]⟩))
      (fun _ => ⟨k,[.load]⟩)

theorem liftOne_exact (t : Finset T) (u : ℤ) (q : Axes T I → ℤ) (i : Axes T I) :
    Exact (liftOne t u q i) (Ferry.liftOne t u q i) := by
  cases i with
  | inr i => exact ⟨rfl,rfl⟩
  | inl j =>
    by_cases h : j ∈ t <;>
      simp [Exact,Emits,liftOne,compose,either,Evaluation.cond,run,getInt,Slot.get,inside,
        Ferry.liftOne,Pulse.read,Pulse.view,Pulse.bit,Pulse.test,Pulse.ref,Pulse.intAdd,h]

def liftAll (v : Axis (Axes T I)) (x : Store (Axes T I) K) (t : Finset T) (u : ℤ) :=
  let a := array v (liftOne t u x.q)
  (⟨Tier.Weak.set x a.value x.B,[.load,.load,.load,.load,.load,.jump] ++ a.events ++
    [.jump,.store,.load,.load,.load,.load,.store,.store,.store,.store,.store]⟩ :
      Evaluation (Store (Axes T I) K))

theorem liftAll_fits (v : Axis (Axes T I)) (x : Store (Axes T I) K) (t : Finset T) (u : ℤ) :
    Fits (liftAll v x t u) (Ferry.liftAll v x t u) := by
  obtain ⟨p,e⟩ := tab_exact v _ _ (liftOne_exact t u x.q)
  unfold Fits
  rw [liftAll,Ferry.liftAll]
  refine ⟨?_,?_⟩
  · dsimp only
    rw [p]
  · dsimp only
    rw [show Arms.Dag.steps _ = 20 from rfl]
    simp only [List.length_append,List.length_cons,List.length_nil,e]
    omega

end
end FastLDMI.Movement
