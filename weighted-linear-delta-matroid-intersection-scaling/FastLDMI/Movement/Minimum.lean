import FastLDMI.Movement.Update

/-! # Visiting the candidate vertices in order -/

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

def minimum (F : Finset W) (q : W → Option ℕ) : List W → Evaluation (Option ℕ)
  | [] => ⟨none,[.tag,.branch,.literal,.store]⟩
  | i::l =>
    let a := minimum F q l
    let b := run update (F,q,i,a.value)
    ⟨b.value,[.tag,.branch,.load,.load,.store,.jump] ++ a.events ++
      [.jump,.store] ++ b.events⟩

theorem minimum_fits (F : Finset W) (q : W → Option ℕ) (l : List W) :
    Fits (minimum F q l) (Ruler.minimum F q l) := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨v,t⟩ := ih
    have h := update_fits F q i (minimum F q l).value
    unfold Fits
    rw [minimum,Ruler.minimum]
    refine ⟨?_,?_⟩
    · dsimp only
      rw [h.1,v]
      rfl
    · dsimp only
      rw [show Arms.Dag.steps _ = 30 from rfl]
      simp only [List.length_append,List.length_cons,List.length_nil]
      have := h.2
      omega

def orDefault : Code (Option ℕ × ℕ) ℕ :=
  .save (.cases (.var (.left .here)) (.var (.right .here)) (.var (.left .here)))

theorem orDefault_run (m : Option ℕ) (n : ℕ) :
    (run orDefault (m,n)).Emits (m.getD n) 6 := by
  cases m <;> exact ⟨rfl,rfl⟩

end
end FastLDMI.Movement
