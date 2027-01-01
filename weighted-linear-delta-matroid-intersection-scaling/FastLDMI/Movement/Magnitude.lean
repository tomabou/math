import FastLDMI.Movement.Entries

/-! # One visit per scalar in each of the two sums -/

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

/-- The recursion can call only the fixed, typed scalar expression.
The value is kept while the remainder is visited. The head and tail
are read by two separate instructions. -/
def accumulate (p : Code (A × V) ℤ) (handles : A) : List V → Evaluation ℕ
  | [] => ⟨0,[.tag,.branch,.literal,.store]⟩
  | i::l =>
    let v := run p (handles,i)
    let z := accumulate p handles l
    let u := run addAbs (v.value,z.value)
    ⟨u.value,[.tag,.branch,.load,.load,.jump] ++ v.events ++ [.store,.jump] ++
      z.events ++ [.jump,.load] ++ u.events⟩

theorem accumulate_fits (p : Code (A × V) ℤ) (handles : A) (q : V → MM.Result ℤ)
    (h : ∀ i, Fits (run p (handles,i)) (q i)) (l : List V) :
    Fits (accumulate p handles l) (Ruler.accumulate q l) := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨v,t⟩ := h i
    obtain ⟨w,u⟩ := ih
    have a := addAbs_run (run p (handles,i)).value (accumulate p handles l).value
    unfold Fits
    rw [accumulate,Ruler.accumulate]
    refine ⟨?_,?_⟩
    · dsimp only
      rw [a.1,v,w]
    · dsimp only
      rw [show Arms.Dag.steps _ = 20 from rfl]
      simp only [List.length_append,List.length_cons,List.length_nil,a.2]
      omega

/-- Only the current index varies. The other two slots are array handles. -/
def weightSum (i₀ : Axis I) (a : I → ℤ) (p : I → Scaling.Mark) :=
  accumulate amount (a,p) i₀.indices

def priceSum (t₀ : Axis T) (d : T → ℤ) :=
  accumulate endpoint d t₀.indices

theorem weightSum_fits (i₀ : Axis I) (a : I → ℤ) (p : I → Scaling.Mark) :
    Fits (weightSum i₀ a p) (Ruler.accumulate (Ruler.digit a p) i₀.indices) :=
  accumulate_fits amount (a,p) _ (amount_fits a p) _

theorem priceSum_fits (t₀ : Axis T) (d : T → ℤ) :
    Fits (priceSum t₀ d) (Ruler.accumulate (Ruler.fee d) t₀.indices) :=
  accumulate_fits endpoint d _ (endpoint_fits d) _

end
end FastLDMI.Movement
