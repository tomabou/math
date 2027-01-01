import FastLDMI.Window.Span.District

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace SpanRun
open Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

/-- Any increasing price belongs to a block containing a decreasing
price. The two nondecreasing directions that include it could not be
tight just after the preceding unit. -/
def Calm (x : Store V K) (a : V → Star.Kind) :=
  ∀ i j, 0 ≤ velocity x.m a i → velocity x.m a j = 1 → tight x.q x.B i j = 0

def Stable (x y : Store V K) (a : V → Star.Kind) :=
  ∀ i j, velocity x.m a i = -1 → velocity x.m a j = 1 →
    tight y.q y.B i j = tight x.q x.B i j

namespace InForce
variable (w : InForce x a t c z₁)
include w

theorem passive (e : 0 ≤ velocity x.m a i) : ¬ z₁.on (inl i) := by
  rw [w.live];omega

theorem same (r₀ : x.m i = x.m j) :
    (display x t).hub (inl i) = (display x t).hub (inl j) := by
  by_cases h : i ∈ t
  · have v := w.base.alone.only i h j (r₀.symm.trans (w.base.alone.fix i h))
    rw [v];rfl
  by_cases h' : j ∈ t
  · have v := w.base.alone.only j h' i (r₀.trans (w.base.alone.fix j h'))
    rw [v];rfl
  simp [display,problem,Motion.head,h,h',r₀]

theorem calm (r₀ : ∀ i k j, z₁.on i → (display x t).hub j = (display x t).hub i →
    ¬z₁.on k → ¬z₁.on j → (display x t).B k j = 0) : Calm x a := by
  intro i j p v₀
  have n : a j ≠ .off := by intro e;rw [velocity_zero.mpr e] at v₀;contradiction
  obtain ⟨k,s₀,b₀⟩ := w.activeCell n
  exact r₀ _ (inl i) (inl j) s₀ (w.same b₀.symm) (w.passive p)
    (w.passive (by omega))

end InForce

end SpanRun

end
end FastLDMI.Gliding
