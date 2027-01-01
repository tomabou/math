import FastLDMI.Window.Signal.Stable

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

structure Regular (x : Store V K) (a : V → Star.Kind) (D : Decision V K) : Prop where
  unmerged : rename x D = x.m
  unchanged : D.mode = a

theorem restored (w : Departure x t s P Y L D u c θ)
    (h : InForce x a t c a₁.trace)
    (e : Quiet (stage P.mate x D u))
    (p : Accounting (display x t) (display (stage P.mate x D u) t) x
      (move P.mate x D u) t F D a₁ a₂)
    (q : InForce (move P.mate x D u) D.mode t (c-u) a₂.trace)
    (v₁ : clock (display x t) x t F a₁ ≤
      clock (display (stage P.mate x D u) t) (move P.mate x D u) t (Gain.full D) a₂) :
    Regular x a D := by
  obtain ⟨n,-,r₀,f⟩ := p.steady v₁
  have v₂ := unchanged w n
  rw [← next_table w e] at f
  exact ⟨v₂,modes h q ((next_names w e).trans v₂) r₀ f⟩

variable (w : Departure x t s P Y L D u c θ) (e₂ : Regular x a D)
include e₂

theorem Regular.head (h : a i = .full) : D.group i = x.m i := by
  simpa only [rename,e₂.unchanged,h,if_pos] using congrFun e₂.unmerged i

include w

theorem Regular.groups : x.m i = x.m j ↔ D.group i = D.group j := by
  rw [← w.motion.rename_iff,e₂.unmerged]

theorem Regular.rate (h : D.rate i ≠ 0) :
    a i = .full ∧ x.m i ≠ i ∧ x.q (x.m i) = x.q i := by
  have z : a i = .full := by
    by_contra v
    exact h (by simp [Decision.rate,w.motion.blank (e₂.unchanged.symm ▸ v)])
  have n : x.m i ≠ i := fun e => h (by simp [Decision.rate,e₂.head z,e])
  have v : D.row i ≠ 0 := by simpa [Decision.rate,e₂.head z,n] using h
  exact ⟨z,n,by rw [← e₂.head z];exact w.valid.graded.mono v⟩

end Signal

end
end FastLDMI.Gliding
