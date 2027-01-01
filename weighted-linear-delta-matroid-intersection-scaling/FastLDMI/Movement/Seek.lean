import FastLDMI.Movement.Tests

/-! # The stopping and continuation branches of doubling -/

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

/-- The only supplied subroutine in the public program is `attempt`. -/
def seek (ask : ℕ → Log V T W K ℕ) (k n : ℕ) : ℕ → ℕ → Log V T W K ℕ
  | 0,_ =>
    let a := ask k
    ⟨a.value,basic [.tag,.branch,.load,.jump] ++ a.path ++ basic [.jump,.store]⟩
  | f+1,j =>
    let g := done k n j
    let l : Path V T W K := basic ([.tag,.branch,.load] ++ g.events ++ [.branch,.load,.jump])
    if g.value then
      let a := ask k
      ⟨a.value,l ++ a.path ++ basic [.jump,.store]⟩
    else
      let a := ask j
      let s := run small (a.value,j)
      let h := l ++ a.path ++ basic ([.jump,.store] ++ s.events ++ [.branch])
      if s.value then
        ⟨a.value,h ++ basic [.load,.store]⟩
      else
        let p := run twiceNat j
        let b := seek ask k n f p.value
        ⟨b.value,h ++ basic (p.events ++ [.load,.load,.index,.jump]) ++ b.path ++
          basic [.jump,.store]⟩

theorem seek_zero (ask : ℕ → Log V T W K ℕ) (orig : ℕ → MM.Result ℕ)
    (ok : ∀ z, (ask z).within (orig z)) (k n j : ℕ) :
    (seek ask k n 0 j).within (Ruler.seek orig k n 0 j) := by
  obtain ⟨z,t⟩ := ok k
  rw [seek,Ruler.seek]
  refine ⟨z,?_⟩
  dsimp only [Log.bill] at t ⊢
  rw [show Arms.Dag.steps _ = 6 from rfl]
  simp only [units_append,units_basic,List.length_cons,List.length_nil]
  omega

end
end FastLDMI.Movement
