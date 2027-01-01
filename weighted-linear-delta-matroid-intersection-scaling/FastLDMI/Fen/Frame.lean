import FastLDMI.Resin.Access
import FastLDMI.Cove.Oracle
import FastLDMI.Jet.Sources

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Fen
open Global.Finder Arms Polar Shoal
noncomputable section

variable {V X K : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Field K] {s : Slots V} {δ : Finset X} {ι : V → X} {π : X → V}
    {x y : V → K} {u v : X → K} {i j k p : V} {z : X} {Q : X → ℤ} {q : V → ℤ}
    {a n m l : ℕ}


open TJ
/-- Coordinate injection into the paired instance and deletion of
the auxiliary coordinates. -/
structure Frame (δ : Finset X) (ι : V → X) (π : X → V) : Prop where
  native : ∀ i, ι i ∉ δ
  back : ∀ i, π (ι i) = i
  full : ∀ i, i ∉ δ → ι (π i) = i

def fill (δ : Finset X) (π : X → V) (x : V → K) (i : X) :=
  if i ∈ δ then 0 else x (π i)

theorem clean (δ : Finset X) (π : X → V) (x : V → K) : blank δ (fill δ π x) :=
  fun _ h => if_pos h

variable {d : Frame δ ι π}
namespace Frame
include d

theorem inj : Function.Injective ι := Function.LeftInverse.injective d.back

theorem val (i : V) : fill δ π x (ι i) = x i := by simp [fill,d.native,d.back]

theorem extend (b : blank δ u) : fill δ π (u ∘ ι) = u := by
  funext i
  by_cases h : i ∈ δ
  · simp [fill,h,b _ h]
  simp [fill,h,d.full _ h]

theorem dot : x ⬝ᵥ (u ∘ ι) = fill δ π x ⬝ᵥ u := by
  apply Fintype.sum_of_injective ι d.inj
  · intro i t
    have y : i ∈ δ := by_contra fun h => t ⟨_,d.full _ h⟩
    rw [clean _ _ _ _ y,zero_mul]
  intro i;rw [val (d:=d) i];rfl

theorem shade (t : ℤ) (q₀ : ∀ i, Q (ι i) = q i) :
    fill δ π (Drift.shade q t x) = Drift.shade Q t (fill δ π x) := by
  funext i
  by_cases m : i ∈ δ
  · simp [fill,m,Drift.shade]
  have a := q₀ (π i)
  rw [d.full _ m] at a
  simp [fill,m,Drift.shade,a]
end Frame


end
end FastLDMI.Fen
