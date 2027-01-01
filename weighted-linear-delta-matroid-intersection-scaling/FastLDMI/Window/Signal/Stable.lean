import FastLDMI.Window.Signal.Modes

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

open Bound Cost
variable [DecidableEq K]

namespace Accounting
variable (p : Accounting E E' x y t F D a₁ a₂)
    (v₁ : clock E x t F a₁ ≤ clock E' y t (Gain.full D) a₂)
include p

theorem weak : clock E' y t (Gain.full D) a₂ ≤ clock E x t F a₁ :=
  (Nat.le_add_left _ _).trans p.tally

include v₁

theorem steady :
    Gain.rise x D = 0 ∧ Gain.fall x D y = 0 ∧ Cost.live a₁.trace = Cost.live a₂.trace ∧
    Bound.solid E a₁.trace = Bound.solid E' a₂.trace := by
  have t₀ := p.tally
  simp only [lostOn,gained,Gain.events] at t₀
  have a : ∀ U V : Finset (H V), (U \ V).card = 0 → U ⊆ V :=
    fun _ _ h => sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
  exact ⟨by omega,by omega,Subset.antisymm (a _ _ (by omega)) (a _ _ (by omega)),
    Subset.antisymm p.growing (a _ _ (by omega))⟩

end Accounting

variable (w : Departure x t s P Y L D u c θ)
include w

theorem unopened (v : Axis V) (v₁ : Gain.fall x D (move P.mate x D u) = 0) :
    Quiet (stage P.mate x D u) := by
  have h := Gain.burst w.motion
  rw [Reporter.exposed w.motion,v₁] at h
  have j := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  apply (free (v:=v) w.motion.pending).mp
  rw [List.isEmpty_iff,← List.toFinset_eq_empty_iff,(Arms.Finish.members_spec _ _).1,j]

theorem unchanged (n : Gain.rise x D = 0) : rename x D = x.m := by
  have h : (Motor.joins x.m D).card ≤ Gain.rise x D := (Gain.growth w.motion).cost
  have z := card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.trans_eq n))
  have j (i : V) : x.m i = x.m (D.group i) := by
    by_contra v
    have k := Motor.joins_iff.mpr (show Many x D (D.group i) from ⟨i,rfl,v⟩)
    rw [z] at k
    contradiction
  funext i
  rw [rename]
  split
  · rename_i m
    exact w.valid.fixed i m (fun k h => by rw [j k,h,← j i])
  rfl

end Signal

end
end FastLDMI.Gliding
