import FastLDMI.Window.Span.Parent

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
namespace InForce
variable (w : InForce x a t c z₁)
include w


variable {I : Type} {σ : V → I}
    (loc : LocalTo σ (tight x.q x.B)) (fixed : ∀ i, σ (x.m i) = σ i)
include loc fixed

theorem source (p : z₁.on (inl i)) : ∃ j ∈ t, σ j = σ i := by
  suffices ∀ n, ∀ i, z₁.on (inl i) → z₁.stamp (inl i) < n →
      ∃ j ∈ t, σ j = σ i from this _ _ p (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro i _ h; omega
  | succ _ ih =>
    intro i u₁ h
    by_cases r₀ : i ∈ t
    · exact ⟨_,r₀,rfl⟩
    obtain ⟨j,k,-,m₀,-,-,w₀,z,t₀⟩ := w.parent u₁ r₀
    obtain ⟨d₀,v,s₀⟩ := ih _ w₀ (by omega)
    exact ⟨_,v,by rw [s₀,loc t₀,← fixed j,m₀,fixed]⟩

theorem district (f : V → K) : Motion.Scope x.m σ t (cruise x.m a f) := by
  refine ⟨fixed,?_,fun _ h _ y => h _ y.symm⟩
  intro i p
  obtain ⟨j,g,q⟩ := w.activeCell p
  obtain ⟨h,v,y⟩ := w.source loc fixed g
  exact ⟨_,v,by rw [y,← fixed j,q,fixed]⟩

end InForce

end SpanRun

end
end FastLDMI.Gliding
