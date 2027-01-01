import FastLDMI.Window.Transit.Trip

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Transit
open Cruise SpanRun Ride Flight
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

variable {σ : V → V} {j₀ k₀ : ℤ}

namespace Trip

theorem nonneg (p : Trip P Y R t c θ x L j₀ y M A) : 0 ≤ j₀ := by
  induction p <;> omega

theorem beginAt (p : Trip P Y R t c θ x L j₀ y M A)
    (e : Begin P Y t c θ x L) : Begin P Y t (c-j₀) (θ-j₀) y M := by
  induction p with
  | zero => simpa only [sub_zero] using e
  | align p q ih =>
    have v := q.mirror
    exact ⟨v.cache (Conform.closed_all _) ih.cache,
      v.clear (Conform.closed_all _) ih.clear,ih.active.single,
      fun i a => (v.parity i).symm.trans (ih.active.parity i a)⟩
  | @shift j y M A D p w ih =>
    obtain ⟨v,q₁⟩ := Patch.advance_ok w.motion
    rw [←sub_sub,←sub_sub]
    refine ⟨v,q₁,⟨ih.active.single,?_⟩⟩
    intro i a
    change (advance P.mate y D 1).q i % 2 = _
    rw [Arbor.moving_price (P:=P.toInput) w.valid i a]
    have := ih.active.parity i a
    omega

theorem follow {M₁ : Polar.Change V K} (p : Trip P Y R t c θ x L j₀ y M A)
    (p₁ : Trip P Y R t (c-j₀) (θ-j₀) y M k₀ z M₁ B) :
    Trip P Y R t c θ x L (j₀+k₀) z M₁ (B*A) := by
  induction p₁ with
  | zero => simpa only [Matrix.one_mul,add_zero] using p
  | align p q ih =>
    rw [Matrix.mul_assoc]
    exact ih.align q
  | shift p q ih =>
    rw [Matrix.mul_assoc,← add_assoc]
    rw [sub_sub,sub_sub] at q
    exact ih.shift q

end Trip

end Transit

end
end FastLDMI.Gliding
