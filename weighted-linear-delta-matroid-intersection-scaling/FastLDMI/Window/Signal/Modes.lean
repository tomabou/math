import FastLDMI.Window.Signal.Post

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Signal
open Cruise SpanRun Ride Flight Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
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
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable {τ τ' : Carry.Ledger V K} {y₀ y₁ : Cab V K}

variable {σ : V → V} {j₀ k₀ : ℤ}

variable {o : Setup P Y x L t c θ} {s₀ : State (H V) K}
    {G : Notebook (H V) K} {p₂ : Keys (H V)} {U : Sheet (H V) K}
    {J₀ : Result (ResultOf V K)} {A₁ : Clerk (H V) K × (H V → Bool)}
    {β : MM.Bank} {ε γ : ℝ} {N : ℕ}

theorem nonterminal (p : InForce x a t c z₁) (u₀ : i ∉ t) :
    inl i ∈ Bound.solid (display x t) z₁ ↔ a i = .full := by
  refine ⟨?_,p.full i⟩
  intro h
  obtain ⟨j,e,z,n⟩ := Bound.mem_solid.mp h
  cases j with
  | inr j => exact (p.blank _ z).elim
  | inl j =>
    have n₁ : j ∉ t := by
      intro h
      simp [display,problem,Motion.head,h,u₀] at e
    have y : x.m j = x.m i := by simpa [display,problem,Motion.head,u₀,n₁] using e
    have k : x.m j ≠ j := by simpa [display,problem,Motion.head,n₁] using n
    rw [← p.flow.same y]
    have w := (p.live _).mp z
    cases h : a j <;> simp [velocity,h,k] at *

theorem visits (p : InForce x a t c z₁) (i : V) :
    z₁.on (inl (x.m i)) ↔ a i = .pin := by
  rw [p.live]
  cases h : a i <;> simp [velocity,p.flow.same (p.flow.fixed i),p.flow.fixed,h]

theorem modes {a' : V → Star.Kind} {z₂ : Trace (H V)} {c' : ℤ}
    (p : InForce x a t c z₁) (r₀ : InForce y a' t c' z₂) (n : y.m = x.m)
    (e : Cost.live z₁ = Cost.live z₂)
    (f : Bound.solid (display x t) z₁ = Bound.solid (display y t) z₂) : a' = a := by
  funext i
  by_cases h : i ∈ t
  · rw [(p.flow.special h).1,(r₀.flow.special h).1]
  have b₀ : a i = .pin ↔ a' i = .pin := by
    rw [← visits p,← visits r₀,n,← Cost.on,← Cost.on,e]
  have j : a i = .full ↔ a' i = .full := by
    rw [← nonterminal p h,← nonterminal r₀ h,f]
  cases h₀ : a i <;> cases h₁ : a' i <;> simp [h₀,h₁] at *

end Signal

end
end FastLDMI.Gliding
