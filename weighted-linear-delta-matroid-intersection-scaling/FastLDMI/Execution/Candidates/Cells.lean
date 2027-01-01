import FastLDMI.Execution.Candidates.Expression

/-! # Four single-entry expressions and their exact costs -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

def clip (cut : Bool) (q : Fin n → ℤ) (h : Fin n) (l : ℤ) (x : Fin n → K)
    (j : Fin n) : Expr K n K :=
  .select (.enabled cut (.either (.same j h)
    (.le (.price q j) (.add (.price q h) (.twice l))))) (.entry x j) .zero

def ratio (t : Fin n → K) (h j : Fin n) : Expr K n K :=
  .mul (.recip (.entry t h)) (.entry t j)

def delta (v : Fin n → K) (h j : Fin n) : Expr K n K :=
  .sub (.entry v j) (.indicator h j)

def update (a : Adapt.Stage K n) (q : Fin n → ℤ) (j : Fin n) : Expr K n ℤ :=
  .add (.price q j) (.select (.bit a.scope j)
    (.select (.same j a.hub) (.height a.len) (.neg (.height a.len))) .origin)

variable [Field K]

theorem clip_exact (cut : Bool) (q : Fin n → ℤ) (h : Fin n) (l : ℤ) (x : Fin n → K)
    (j : Fin n) :
    eval (clip cut q h l x j) = ⟨Adapt.selected cut q h l x j,14⟩ := by
  have top (b : Bool) : true ≤ b ↔ b = true := by cases b <;> decide
  cases cut <;> simp [clip,eval,Adapt.selected,Polar.trimFan,two_mul,top]

theorem ratio_exact (t : Fin n → K) (h j : Fin n) :
    eval (ratio t h j) = ⟨(t h)⁻¹ * t j,6⟩ := by
  simp only [ratio,eval,one_div]

theorem delta_exact (v : Fin n → K) (h j : Fin n) :
    eval (delta v h j) = ⟨v j - if h = j then 1 else 0,6⟩ := by
  simp only [delta,eval]

theorem update_exact (a : Adapt.Stage K n) (q : Fin n → ℤ) (j : Fin n) :
    eval (update a q j) = ⟨a.pay q j,12⟩ := by
  simp only [update,eval,decide_eq_true_eq,Adapt.Stage.pay,Adapt.Stage.shift]

end
end FastLDMI.Candidates
