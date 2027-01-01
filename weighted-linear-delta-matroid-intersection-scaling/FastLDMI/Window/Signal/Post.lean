import FastLDMI.Window.Signal.Flow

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

theorem expose
    (q : Begin P Y t (c-u) (θ-u) (move P.mate x D u) M)
    (a : Lowering x D y₁.doc.trace)
    (p : Passage b d P.mate Y R t order x D u y₀ y₁)
    (r : ProperMotion P x t D) (i₀ : ∀ i, ¬ R i → D.mode i = .off) :
    let y := move P.mate x D u
    Open P Y R t (c-u) (θ-u) y M D.mode y₁.doc.trace ∧
    Ready b Y R t order d y (display y t) (Gain.full D) y₁ := by
  have s₀ := p.ready
  rw [← next_table w e] at s₀
  have k := s₀.promises.ready.book
  have d : InForce (move P.mate x D u) D.mode t (c-u) y₁.doc.trace := by
    refine ⟨next_flow w e,(q.cache.active q.active).toBase,?_,a.right,
      fun i h => (s₀.promises.marked i (Gain.mem_full.mpr h)).2,k.ordered⟩
    intro i
    rw [a.left, next_speed w e, Decision.step_neg]
  exact ⟨⟨q,d,r,i₀,d.calm k.opens.quiet⟩,s₀⟩

end Signal

end
end FastLDMI.Gliding
