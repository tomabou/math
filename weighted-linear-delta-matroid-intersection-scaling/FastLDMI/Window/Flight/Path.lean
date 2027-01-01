import FastLDMI.Window.Ride.Solve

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

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}
/-- Physical histories expose both the basis changes and the decisions, including
those whose ordinary edges are reoriented before returning a clipped forest. -/
inductive Path (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) :
    ℕ → Store V K → Polar.Change V K → Matrix V V K → Prop
  | zero : Path P Y R t c θ x L 0 x L 1
  | align {j y M A z B}
      (p : Path P Y R t c θ x L j y M A)
      (q : Reshape P Y R y z B) :
      Path P Y R t c θ x L j z (Polar.basis B*M) (B*A)
  | shift {j y M A D s} {u : ℕ}
      (p : Path P Y R t c θ x L j y M A)
      (w : Departure y t s P Y M D u (c-j) (θ-j))
      (r : ProperMotion P y t D) (h : ∀ i, ¬ R i → D.mode i = .off) :
      Path P Y R t c θ x L (j+u) (move P.mate y D u)
        (Tier.moved P.mate y M D u) (Tier.combined P.mate y D u * A)

structure Begin (P : Tier.Book V K) (Y : Tier.Bin V K) (t : Finset V)
    (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) : Prop where
  cache : Tier.Cache P Y All x L
  clear : Tier.Clear Y All x θ
  active : Active P.toInput x t c

theorem Path.beginAt (p : Path P Y R t c θ x L a₀ y M A)
    (e : Begin P Y t c θ x L) : Begin P Y t (c-a₀) (θ-a₀) y M := by
  induction p with
  | zero => simpa only [Nat.cast_zero,sub_zero] using e
  | align p q ih =>
    have v := q.mirror
    exact ⟨v.cache (Conform.closed_all _) ih.cache,
      v.clear (Conform.closed_all _) ih.clear,ih.active.single,
      fun i a => (v.parity i).symm.trans (ih.active.parity i a)⟩
  | @shift j y M A D s u p w r h ih =>
    obtain ⟨v,q⟩ := Patch.advance_ok w.motion
    rw [Nat.cast_add,←sub_sub,←sub_sub]
    refine ⟨v,q,⟨ih.active.single,?_⟩⟩
    intro i a
    change (advance P.mate y D u).q i % 2 = _
    rw [Arbor.moving_price (P:=P.toInput) w.valid i a]
    have := ih.active.parity i a
    omega

structure PermitAll (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (n d : ℕ) : Prop where
  given : Begin P Y t c θ x L
  normal : Tier.Normal n Y All x
  range : (d : ℤ) ≤ θ
  closed : ∀ {j y M A}, j ≤ d → Path P Y R t c θ x L j y M A →
    Tier.Sectional.Closed y.m R
  legal : ∀ {j y M A D s}, j < d → Path P Y R t c θ x L j y M A →
    Departure y t s P Y M D 1 (c-j) (θ-j) →
    ProperMotion P y t D ∧ (∀ i, ¬ R i → D.mode i = .off)

end Flight

end
end FastLDMI.Gliding
