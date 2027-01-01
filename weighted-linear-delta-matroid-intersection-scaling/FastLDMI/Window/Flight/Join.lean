import FastLDMI.Window.Flight.Path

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
theorem embedded (p : Trek P Y R t c θ x L a₀ y M A) :
    Path P Y R t c θ x L a₀ y M A := by
  induction p with
  | zero => exact .zero
  | step p w r h ih => exact .shift ih (u:=1) w r h

theorem Path.join (p : Path P Y R t c θ x L a₀ y M A)
    (q : Path P Y R t (c-a₀) (θ-a₀) y M k₀ z W B) :
    Path P Y R t c θ x L (a₀+k₀) z W (B*A) := by
  induction q with
  | zero => rw [Matrix.one_mul];exact p
  | align q r ih => rw [Matrix.mul_assoc];exact .align ih r
  | @shift j y M A D s u p w r h ih =>
    rw [Matrix.mul_assoc,←Nat.add_assoc]
    rw [sub_sub,sub_sub,←Nat.cast_add] at w
    exact .shift ih w r h

theorem PermitAll.suffix (e : PermitAll P Y R t c θ x L n d)
    (p : Path P Y R t c θ x L a₀ y M A) (a : Tier.Normal n Y All y)
    (k : a₀+k₀ ≤ d) :
    PermitAll P Y R t (c-a₀) (θ-a₀) y M n k₀ := by
  refine ⟨p.beginAt e.given,a,by have := e.range;omega,?_,?_⟩
  · intro j z W B h q
    exact e.closed (by omega) (p.join q)
  intro j z W B D s h q w
  rw [sub_sub,sub_sub,←Nat.cast_add] at w
  exact e.legal (by omega) (p.join q) w

theorem PermitAll.reduce (e : PermitAll P Y R t c θ x L n d) :
    Permit P Y R t c θ x L n d :=
  ⟨⟨e.given.cache,e.given.clear,e.given.active,fun i => incoming e.normal R i 0⟩,
    e.range,fun h q w => e.legal h (embedded q) w⟩

theorem PermitAll.short (e : PermitAll P Y R t c θ x L n d) (k : k₀ ≤ d) :
    PermitAll P Y R t c θ x L n k₀ :=
  ⟨e.given,e.normal,by have := e.range;omega,fun h q => e.closed (h.trans k) q,
    fun h q w => e.legal (h.trans_le k) q w⟩

def Arrived (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (d j : ℕ) :=
  j = d ∨ ∃ z M A, Path P Y R t c θ x L j z M A ∧ ¬ Stopped z.m (tight z.q z.B) t

end Flight

end
end FastLDMI.Gliding
