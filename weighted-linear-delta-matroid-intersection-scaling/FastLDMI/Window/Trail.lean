import FastLDMI.Window.Restricted

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Matrix V V K} {H : (V → K) → Prop} {S U : Finset V}
  {c f g b u v : V → K} {x y : K}

/-!
# Transmitting an old coordinate through the permitted pairs

These statements use the kernel criterion for a nonsingular alternating
matrix. A row `f` measures the active coordinate of the last block of
a path. The relation `H` means that every old active coordinate vanishes.
The argument works in characteristic two.
-/

def Wires (A : Matrix V V K) (S : Finset V) (c f : V → K) : Prop :=
  ∀ (u : V → K) (x y : K), Supp S u → c ⬝ᵥ u = 0 → f ⬝ᵥ u = 0 →
    (∀ z, Supp S z → z ⬝ᵥ A *ᵥ u + x * (c ⬝ᵥ z) + y * (f ⬝ᵥ z) = 0) →
      u = 0 ∧ x = 0 ∧ y = 0

def Prev (A : Matrix V V K) (H : (V → K) → Prop) (S : Finset V)
    (c f : V → K) : Prop :=
  ∀ (u : V → K) (x : K), Supp S u → f ⬝ᵥ u = 0 →
    (∀ z, Supp S z → H z → z ⬝ᵥ A *ᵥ u + x * (c ⬝ᵥ z) = 0) →
      H u ∧ x = 0

structure Trail (A : Matrix V V K) (H : (V → K) → Prop) (S : Finset V)
    (c f : V → K) : Prop where
  prev : Prev A H S c f
  wires : Wires A S c f

structure Link (A : Matrix V V K) (H : (V → K) → Prop) (S : Finset V)
    (f b : V → K) : Prop where
  exposed : ∃ z, Supp S z ∧ f ⬝ᵥ z ≠ 0
  pos : Supp S b
  dark : f ⬝ᵥ b = 0
  old : ∀ z, Supp S z → f ⬝ᵥ z = 0 → H z
  free : ∀ z, Supp S z → f ⬝ᵥ z = 0 → z ⬝ᵥ A *ᵥ b = 0
  rigid : ∀ u, Supp S u → f ⬝ᵥ u = 0 →
    (∀ z, Supp S z → f ⬝ᵥ z = 0 → z ⬝ᵥ A *ᵥ u = 0) → ∃ t : K, u = t • b

structure Append (A : Matrix V V K) (H : (V → K) → Prop)
    (S U : Finset V) (c f g b : V → K) : Prop extends Link A H U g b where
  plus : ∀ u v, H u → H v → H (u+v)
  silent : ∀ z, Supp S z → g ⬝ᵥ z = 0
  blank : c ⬝ᵥ b = 0
  pair : ∀ u v, Supp S u → H u → Supp U v → g ⬝ᵥ v = 0 → u ⬝ᵥ A *ᵥ v = 0
  enters : ∃ a : K, a ≠ 0 ∧ ∀ z, Supp S z → z ⬝ᵥ A *ᵥ b = a * (f ⬝ᵥ z)

omit [Fintype V] in
theorem separate (d : Supp (S ∪ U) u) : ∃ t v, Supp S t ∧ Supp U v ∧ u = t+v := by
  refine ⟨fun i => if i ∈ S then u i else 0,fun i => if i ∈ S then 0 else u i,
    fun i h => if_neg h,?_,?_⟩
  · intro i h
    dsimp only
    split
    · rfl
    exact d i (by simp [*,h])
  ext i
  simp only [Pi.add_apply]
  split <;> simp

omit [Fintype V] [DecidableEq V] in
theorem sub_supp (a : Supp S u) (b : Supp S v) (t : K) : Supp S (u - t • v) := by
  intro i h; simp [a i h,b i h]

end
end FastLDMI.Gliding
