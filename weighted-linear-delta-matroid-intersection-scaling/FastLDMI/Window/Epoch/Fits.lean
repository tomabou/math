import FastLDMI.Window.Epoch.Coast

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Epoch
open Cruise SpanRun Ride Transit Signal Load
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

variable {z₂ z₃ : Trace (H V)} {A₀ B₀ : Finset (V × V)}

variable [DecidableEq K]

variable {N₁ : Polar.Change V K} {y₂ : Cab V K} {e₀ : Bool}
open Flight (Begin)

def depth (n : ℕ) := 260*n+2

structure Fits (P : Tier.Book V K) (Y : Tier.Bin V K)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) (d : ℕ)
    (E : Data (H V) K) (F : Finset V) (a₁ : Papers (H V) K) : Prop where
  enough : 2 * clock E x t F a₁ + 1 ≤ d
  full : 2 * clock E x t F a₁ + 1 = d → Tight P Y t c θ x L E a₁

theorem initial (v : Axis V) : Fits P Y t c θ x L (depth v.len) E F a₁ := by
  have p := clock_le E x t F a₁
  rw [v.length_eq]
  unfold depth
  exact ⟨by omega,fun h => False.elim (by omega)⟩

theorem Fits.next (h : Fits P Y t c θ x L (d+1) E F a₁)
    (p : clock E' y t J a₂ ≤ clock E x t F a₁)
    (g : clock E x t F a₁ ≤ clock E' y t J a₂ →
      ¬ Tight P Y t c θ x L E a₁ ∧ Tight P Y t (c-l) (θ-l) y M E' a₂) :
    Fits P Y t (c-l) (θ-l) y M d E' J a₂ := by
  have q := h.enough
  by_cases u : clock E x t F a₁ ≤ clock E' y t J a₂
  · obtain ⟨n,r⟩ := g u
    have v := mt h.full n
    exact ⟨by omega,fun _ => r⟩
  exact ⟨by omega,fun h => False.elim (by omega)⟩

structure Piece (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ u : ℤ) (x : Store V K) (L : Polar.Change V K)
    (b d : ℕ) (order : List V) (E : Data (H V) K) (F : Finset V)
    (y₁ : Cab V K) (l : ℤ) (y : Store V K) (M : Polar.Change V K)
    (E' : Data (H V) K) (y₂ : Cab V K) : Prop where
  ready : Ready b Y R t order d y E' F y₂
  travel : ∃ A, Trip P Y R t c θ x L l y M A ∧
    y₂.ledger.operator y.m = A * y₁.ledger.operator x.m
  bound : l ≤ u
  fits : l < u → Fits P Y t (c-l) (θ-l) y M d E' F y₂.doc
  turns : y₂.ledger.s = y₁.ledger.s
  names : y.m = x.m

end Epoch

end
end FastLDMI.Gliding
