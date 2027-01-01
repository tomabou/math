import FastLDMI.Window.Span.Transport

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

theorem dataEdge (w : InForce x a t c z₁) (s₀ : Stable x y a)
    (h : z₁.on α) (b : z₁.on η) (q₀ : (display x t).hub ξ = (display x t).hub η) :
    z₁.edge (display y t) α ξ = z₁.edge (display x t) α ξ := by
  by_cases z : z₁.on ξ
  · simp only [Trace.edge,if_pos z]
  simpa only [Trace.edge,if_neg z] using w.listens h b z q₀ s₀

theorem arc (w : InForce x a t c z₁)
    (n : y.m = x.m) (s₀ : Stable x y a)
    (f g : H V → K) (u₂ v₂ : H V → Finset (H V))
    (u₁ : Archive (display x t) (display x t) (z₁.roster (display x t) f u₂) r r₀) :
    Archive (display y t) (display y t) (z₁.roster (display y t) g v₂) r r₀ := by
  have h : (display y t).hub = (display x t).hub := by simp [display,problem,n]
  exact transport (U:=z₁.roster (display x t) f u₂) (W:=z₁.roster (display y t) g v₂)
    h rfl rfl h (fun i j k vi vk q₀ => dataEdge (α:=k) (η:=i) (ξ:=j) w s₀ vk vi q₀) u₁

end SpanRun

end
end FastLDMI.Gliding
