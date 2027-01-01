import FastLDMI.Window.Signal.Supplement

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

variable (w : Departure x t s P Y L D u c θ)
    (e : Quiet (stage P.mate x D u))
include w e

theorem next_names : (move P.mate x D u).m = rename x D :=
  (Patch.same_m w.motion).trans e.names

theorem next_table :
    display (move P.mate x D u) t = display (stage P.mate x D u) t := by
  rw [Reporter.shown w.motion,e.release_eq w.motion.pending]

theorem next_speed (i : V) :
    velocity (move P.mate x D u).m D.mode i = D.step x.m i := by
  rw [next_names w e]
  cases h : D.mode i <;> simp [velocity,Decision.step,rename,h]

theorem next_flow :
    let y := move P.mate x D u
    Flow y.m D.mode t y.q (c-u) := by
  dsimp only
  rw [next_names w e]
  refine ⟨w.motion.fixed,fun _ _ p => w.motion.same (w.motion.rename_iff.mp p),?_,?_⟩
  · intro i p
    have z := (w.valid.shape.special p).1
    exact ⟨z,by simpa only [rename,z,reduceCtorEq,if_false] using w.valid.input.base.alone.fix i p⟩
  intro i p
  have k := w.valid.graded.live p
  have r : D.step x.m i ≠ 0 := by
    cases h : D.mode i with
    | off => exact (p h).elim
    | pin | full => simp [Decision.step,h];split <;> decide
  change (x.q i + u * D.step x.m i) % 2 = _
  rcases D.options x.m i with h|h|h <;> rw [h] <;> simp <;> omega

end Signal

end
end FastLDMI.Gliding
