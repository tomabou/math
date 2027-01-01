import FastLDMI.Window.Flight.Stop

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
variable {out out' : Output V K} {a₁ : Layering.View V K} {fee : ℕ}

structure Hot (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (n d κ : ℕ) (out : Output V K) : Prop where
  bound : out.1 ≤ d
  arrived : Arrived P Y R t c θ x L d out.1
  loose : ∀ i, Before n Y R out.2.1 i out.1
  history : ∃ M A, Path P Y R t c θ x L out.1 out.2.1 M A ∧ Action A κ out.2.2

theorem opened (e : PermitAll P Y (· ∈ F) t c θ x L n d)
    (p : Layering.Exposed v P Y F n b d fee x a₁ A) :
    Permit P Y (· ∈ F) t c θ a₁.tree (Polar.basis A*L) n d := by
  have w := e.suffix (Path.align .zero p.shape) (Canopy.normal p.deep) (k₀:=d)
    (zero_add d).le
  simpa only [Nat.cast_zero,sub_zero] using w.reduce

def prepend (a₁ : Layering.View V K) (y : Output V K) : Output V K :=
  (y.1,y.2.1,Layering.combine a₁.act y.2.2)

theorem middle (e : PermitAll P Y (· ∈ F) t c θ x L n d)
    (p : Layering.Exposed v P Y F n b d fee x a₁ A)
    (h : Outcome P Y (· ∈ F) t c θ a₁.tree (Polar.basis A*L) d out.1 k₀ out.2) :
    Hot P Y (· ∈ F) t c θ x L n d (Layering.allowance v.len b fee+k₀+5) (prepend a₁ out) := by
  obtain ⟨k,l,M,B,r,u⟩ := h
  have z := r.entry (opened e p).entry
  have v : Path P Y (· ∈ F) t (c-(0:ℕ)) (θ-(0:ℕ)) a₁.tree
      (Polar.basis A*L) out.1 out.2.1 M B := by simpa only [Nat.cast_zero,sub_zero] using embedded r
  have a := (Path.align (Path.zero (c:=c) (θ:=θ) (L:=L) (t:=t)) p.shape).join v
  rw [zero_add,Matrix.mul_one] at a
  exact ⟨k,l.imp_right (fun f => ⟨_,_,_,a,f⟩),z.loose,M,_,a,Action.join p.capsule u⟩

end Flight

end
end FastLDMI.Gliding
