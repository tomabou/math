import FastLDMI.Global.Tape.Point

/-! # The generated instructions are linear on the full ambient space -/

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

include d₀ o in
theorem add_scale (x y : U → K) (z : K) :
    let t := stage D k s₀ q a₀ l₀ m₀ η δ
    Feed.act t (x + z • y) = Feed.act t x + z • Feed.act t y := by
  dsimp only
  ext r
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have eq (a : V → U) : (x+z•y) ∘ a = x ∘ a + z•(y ∘ a) := rfl
  by_cases e : ∃ i, r = D.live i
  · obtain ⟨i,rfl⟩ := e
    cases δ
    · simp only [live_fw d₀ o,eq,mulVec_add,mulVec_smul,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul]
    simp only [live_bw d₀ o,eq,mulVec_add,mulVec_smul,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    split <;> ring
  by_cases h : ∃ i ∈ m₀.special, r = D.archive i
  · obtain ⟨i,p,rfl⟩ := h
    simp only [archive d₀ p,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  push Not at e h
  rw [untouched e h,untouched e h,untouched e h]
  rfl

def Linear (s : Stage U K) := ∃ A : Matrix U U K, ∀ x, Feed.act s x = A *ᵥ x

theorem of_add_scale (t : Stage U K) (h : ∀ x y (z : K),
    Feed.act t (x + z • y) = Feed.act t x + z • Feed.act t y) :
    Linear t := by
  have add (x y) : Feed.act t (x+y) = Feed.act t x + Feed.act t y := by
    simpa using h x y 1
  have zero : Feed.act t 0 = 0 := by
    have b := add (0 : U → K) 0
    simpa using b
  have smul (z : K) (x : U → K) : Feed.act t (z • x) = z • Feed.act t x := by
    simpa [zero] using h (0 : U → K) x z
  let f : (U → K) →ₗ[K] (U → K) := ⟨⟨Feed.act t,add⟩,smul⟩
  exact ⟨LinearMap.toMatrix' f,fun x => (LinearMap.toMatrix'_mulVec f x).symm⟩

include d₀ o in
theorem linear : Linear (stage D k s₀ q a₀ l₀ m₀ η δ) :=
  of_add_scale _ (add_scale d₀ o)

end
end FastLDMI.Global.Tape
