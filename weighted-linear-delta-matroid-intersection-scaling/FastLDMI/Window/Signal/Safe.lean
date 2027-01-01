import FastLDMI.Window.Signal.Fixed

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

variable [DecidableEq K]
variable (w : Departure x t s P Y L D u c θ) (e₂ : Regular x a D)
include w e₂

theorem Regular.shear : Shear x.m a D.rate :=
  fun _ h => ⟨(e₂.rate w h).1,(e₂.rate w h).2.1⟩

theorem Regular.fits : Matches x.m x.q D.rate :=
  fun _ h => (e₂.rate w h).2.2

theorem Regular.pending : (Carry.pending x.m D.rate).transformed x.B = D.transformed x.B := by
  have y : (Carry.pending x.m D.rate).mix = D.mix := by
    ext i j
    by_cases n : D.rate j = 0
    · simp [Decision.mix,(e₂.shear w).same_rate,n]
    have k := e₂.head (e₂.rate w n).1
    simp only [Decision.mix,Matrix.of_apply,(e₂.shear w).same_rate,k]
    rfl
  simp only [Decision.transformed,Decision.back,y]

omit w in
theorem Regular.down (i : V) : velocity x.m a i = -1 ↔ D.down x.m i := by
  cases h : a i with
  | pin | off => simp [velocity,Decision.down,h,e₂.unchanged]
  | full => simp [velocity,Decision.down,h,e₂.unchanged,e₂.head h]

theorem Regular.safe : Cruise.Safe x.m a x.q ((Carry.pending x.m D.rate).transformed x.B) := by
  intro i j y z
  have u : D.down x.m i ∨ D.mode i = .off := by
    rcases velocity_cases x.m a i with h|h|h
    · exact .inl ((e₂.down i).mp h)
    · exact .inr (by rw [e₂.unchanged];exact velocity_zero.mp h)
    have t := z.1
    omega
  have k := w.valid.clear ((e₂.groups w).not.mp y) u ((e₂.down j).mp z.2.1)
  rw [← Decision.form,← w.valid.graded.leading w.valid.bound,tight_apply,
    if_pos (by have := z.2.2;omega)] at k
  rw [e₂.pending w]
  exact k

end Signal

end
end FastLDMI.Gliding
