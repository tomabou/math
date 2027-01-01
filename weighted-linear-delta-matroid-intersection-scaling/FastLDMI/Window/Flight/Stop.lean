import FastLDMI.Window.Flight.Join

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Flight
open Patch Foil DTree Total Watch Ride Canopy
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
  {τ τ' : Carry.Ledger V K} {β : MM.Bank} {ε γ : ℝ} {N : ℕ} {o : Setup P Y x L t c θ}
  {J₀ : Result (ResultOf V K)}

variable {y₀ y₁ : Cab V K}

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}variable {u₁ u₂ : Session.Capsule V K}

abbrev Output (V K : Type) := ℕ × Store V K × Session.Capsule V K

def Action (A : Matrix V V K) (κ : ℕ) (u₁ : Session.Capsule V K) :=
  ∀ X, (u₁ X).Ensures (· = X * A⁻¹) κ

theorem Action.join (p : Action A k₀ u₁) (q : Action B k₁ u₂) :
    Action (B*A) (k₀+k₁+5) (Layering.combine u₁ u₂) := by
  intro X
  obtain ⟨a,e⟩ := p X
  obtain ⟨f,g⟩ := q (u₁ X).val
  constructor
  · change (u₂ (u₁ X).val).val = _
    rw [f,a,Matrix.mul_inv_rev,Matrix.mul_assoc]
  change 2+(2+((u₁ X).time+1+(u₂ (u₁ X).val).time)) ≤ _
  omega

theorem Action.weaken (p : Action A k₀ u₁) (e : k₀ ≤ k₁) : Action A k₁ u₁ :=
  fun X => ⟨(p X).1,(p X).2.trans e⟩

structure Finished (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (n d κ : ℕ) (out : Output V K) : Prop where
  bound : out.1 ≤ d
  arrived : Arrived P Y R t c θ x L d out.1
  normal : Tier.Normal n Y All out.2.1
  history : ∃ M A, Path P Y R t c θ x L out.1 out.2.1 M A ∧ Action A κ out.2.2

variable {y₂ : Output V K}

theorem Finished.weaken (p : Finished P Y R t c θ x L n d k₀ y₂) (e : k₀ ≤ k₁) :
    Finished P Y R t c θ x L n d k₁ y₂ := by
  obtain ⟨v,a,g,M,A,q,h⟩ := p
  exact ⟨v,a,g,M,A,q,h.weaken e⟩

theorem Finished.early (p : Finished P Y R t c θ x L n d k₀ y₂) (h : y₂.1 ≠ d)
    (e : d ≤ k₁) : Finished P Y R t c θ x L n k₁ k₀ y₂ :=
  ⟨p.bound.trans e,.inr (p.arrived.resolve_left h),p.normal,p.history⟩

end Flight

end
end FastLDMI.Gliding
