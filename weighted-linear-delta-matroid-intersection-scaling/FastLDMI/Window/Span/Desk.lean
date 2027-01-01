import FastLDMI.Window.Span.Archive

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

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable [DecidableEq K]

def refresh (a₁ : Papers (H V) K) (m : V → V) (q : V → ℤ)
    (ρ : V → V → Result K) (t : Finset V) :
    Papers (H V) K :=
  ⟨desk (Reporter.view m q ρ t),a₁.trace,a₁.cache,fun _ => true⟩

theorem permit (g₁ : Function.Injective r) (s₀ : (display x t).hub α = α)
    (h : z₁.on ((display x t).hub α)) :
    Priority r (family (display x t).hub α) ((display x t).hub α)
      (((desk p₀).plan z₁ (display x t)).read ((display x t).hub α)) := by
  intro i v t₀
  have e : (display x t).hub α = i := by
    by_contra n
    exact t₀ (by simp [Clerk.plan,Trace.roster,Trace.read,h,n,desk])
  rw [e]
  exact ⟨v,le_rfl⟩

theorem compass (g₁ : Function.Injective r) :
    Compass (desk p₀) z₁ (display x t) (display x t) r (fun _ => true) := by
  refine ⟨g₁,?_,fun j h _ p => permit g₁ h p⟩
  intro j h _
  rw [h]
  exact ⟨Subset.rfl,fun _ _ _ v _ => v⟩

theorem one (p₀ : Bank (H V) K) (a₁ : Papers (H V) K) (x : Store V K)
    (t : Finset V) :
    Total.effort (display x t) (display x t)
      (⟨desk p₀,a₁.trace,a₁.cache,fun _ => true⟩ : Papers (H V) K) = 1 := by
  simp [Total.effort,Bound.reopens,Bound.growth,Bound.light,Cost.spent,
    Cost.weightOf,Clerk.burst,desk]

end SpanRun

end
end FastLDMI.Gliding
