import FastLDMI.Window.Total.Select
import FastLDMI.Execution.Relay.Choose

/-! # Use the generated arrays in the full scan selection procedure -/

namespace FastLDMI.Gliding.Columns
open DTree MM Motion Star Scan Polar Bundle Arbor
noncomputable section
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 2100
set_option maxRecDepth 2800

open Total Arms.Dag
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    (v : Index V) (h : Index (H V)) (t : Finset V) (q : V → ℤ) (c : ℤ)
    (a : Papers (H V) K) (r : H V → ℕ)

def price (q : V → ℤ) (c : ℤ) : H V → Result ℤ
  | .inl i => ⟨q i,steps [.read,.jump,.read,.read,.read,.read,.write]⟩
  | .inr _ => ⟨0-c,steps [.read,.jump,.read,.read,.read,.add,.write]⟩

omit [DecidableEq V] in
theorem price_eq (i : H V) :
    price q c i = ⟨augmented q c i,steps [
      .read,.jump,.read,.read,.read,.add,.write]⟩ := by
  cases i with
  | inl => rfl
  | inr => simp only [price,zero_sub]; rfl

def pickColumns (z : K → Bool) :=
  let u := h.fill 0 (price q c)
  let p := addresses h u.value
  let k := sweep h a.clerk a.trace p.value a.cache r a.keep
  let d := choose k.value.desk a.clerk.now v t z
  (⟨(d.value,k.value),u.cost+p.cost+k.cost+d.cost+steps [.read,.read,.read,.jump,
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,
    .write]⟩ : Result (Decision V K × Sheet (H V) K))

theorem pick_eq {z : K → Bool} (w : ∀ x, z x = true ↔ x = 0) :
    pickColumns v h t q c a r z = Total.pick v h t q c a r := by
  simp only [pickColumns,Total.pick,funext (price_eq q c),choose_eq _ _ _ _ w]

end
end FastLDMI.Gliding.Columns

