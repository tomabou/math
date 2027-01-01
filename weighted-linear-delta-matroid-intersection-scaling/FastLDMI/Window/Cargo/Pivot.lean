import FastLDMI.Window.Span.Fund

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cargo
open Cruise SpanRun Ride
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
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

def blend (τ : Carry.Ledger V K) (f : V → K) : Carry.Ledger V K := ⟨τ.s,f+τ.f⟩

theorem valid (u : Carry.Valid b F m τ) (z₀ : Carry.contains F f) :
    Carry.Valid b F m (blend τ f) := by
  refine ⟨u.good,u.alt,u.fixed,?_,u.events,u.past⟩
  intro i h
  by_contra v₁
  exact h (by simp [blend,Carry.zeroed u.marked v₁,Carry.zeroed z₀ v₁])

theorem operator (p : ∀ i, m (m i) = m i) (τ : Carry.Ledger V K) (f : V → K) :
    (blend τ f).operator m = (Carry.pending m f).forward * τ.operator m := by
  simp only [Carry.Ledger.operator,blend,add_forward p,Matrix.mul_assoc]

theorem read (p : ∀ i, m (m i) = m i) (τ : Carry.Ledger V K) (f : V → K) :
    (blend τ f).read m = (Carry.pending m f).transformed (τ.read m) :=
  add_transformed p _ _ _

theorem mask (p : ∀ i, m (m i) = m i) (X : Matrix V V K) (f : V → K) :
    (Carry.pending m f).transformed (remainder m X) =
      remainder m ((Carry.pending m f).transformed X) := by
  ext i j
  by_cases u : m i = m j
  · rw [Motion.Code.sparse]
    have a : m i = m (m j) := by rw [p,u]
    have b : m (m i) = m j := by rw [p,u]
    have c : m (m i) = m (m j) := by rw [p,a]
    simp only [Carry.pending,remainder_between _ _ _ _ u,remainder_between _ _ _ _ a,
      remainder_between _ _ _ _ b,remainder_between _ _ _ _ c,mul_zero,sub_zero]
  have a : m i ≠ m (m j) := by rw [p];exact u
  have b : m (m i) ≠ m j := by rw [p];exact u
  have c : m (m i) ≠ m (m j) := by rw [p,p];exact u
  rw [remainder_get u,Motion.Code.sparse,Motion.Code.sparse]
  simp only [Carry.pending,remainder_get u,remainder_get a,remainder_get b,remainder_get c]

end Cargo

end
end FastLDMI.Gliding
