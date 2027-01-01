import FastLDMI.Global.Tape.Mirror

/-! # Linear formulas on both special and ordinary rows -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}
variable {D : Press.Layout V U} {k h p j : V} {b : U}
    {s₀ : Slots V} {η f g : V → K} {q : V → ℤ} {a₀ l₀ : ℤ}
    {m₀ : Heavy.Machine V K} {u : Record V K} {src : (V → K) → ℕ → K}
    {x y : U → K} {δ : Bool}
    (d₀ : Press.Placed D m₀) (o : Heavy.Core k p s₀ f h u m₀ src γ)

open Press

include o in
theorem correction (D : Press.Layout V U) (δ : Bool) (x : U → K)
    (r : j ∉ m₀.special) :
    let t := x ∘ focus D δ
    adjustment m₀ η k j (readout D m₀ δ x) =
      (Shadow.shave k η (Shadow.pureRows k p u f) *ᵥ t) j - t j := by
  let t := x ∘ focus D δ
  obtain ⟨v,g⟩ := (o.explicit t).1
  have w : offset m₀ (readout D m₀ δ x).2 j = offset m₀ (src t) j := by
    unfold offset
    congr 1
    exact List.map_congr_left fun w p => congrArg (w.coeff j * ·) (g w p)
  have a : (readout D m₀ δ x).1 k = baseRow k p u f t k := v k o.blank
  have n : j ≠ k := fun e => r (e ▸ o.blank)
  dsimp only
  rw [adjustment,a,w,Shadow.shave_vec,Shadow.pure_apply]
  change _ = baseRow k p u f t j - η j * baseRow k p u f t k - t j
  rw [show baseRow k p u f t j = u.vector j ⬝ᵥ t by rw [baseRow,if_neg n],o.others j r]
  abel

include d₀ o in
theorem live_fw :
    Feed.act (stage D k s₀ q a₀ l₀ m₀ η false) x (D.live j) =
      (Shadow.shave k η (Shadow.pureRows k p u f) *ᵥ (x ∘ D.live)) j := by
  rw [Press.forward d₀ o,Shadow.shave_vec,Shadow.pure_apply]

include d₀ o in
theorem live_bw :
    Feed.act (stage D k s₀ q a₀ l₀ m₀ η true) x (D.live j) =
      if j ∈ m₀.special then x (D.archive j)
      else x (D.live j) - ((Shadow.shave k η (Shadow.pureRows k p u f) *ᵥ (x ∘ D.archive)) j -
        x (D.archive j)) := by
  by_cases r : j ∈ m₀.special
  · rw [special d₀ r,if_pos r,if_pos rfl]
  rw [shared d₀ r,correction o D true x r,if_neg r]
  exact (sub_eq_add_neg ..).symm

end
end FastLDMI.Global.Tape
