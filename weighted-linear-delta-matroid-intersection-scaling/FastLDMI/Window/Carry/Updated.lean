import FastLDMI.Window.Carry.Ledger

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

open Session (Live)
variable {s s' : Live V K} {d₀ : MM.Bank} {ε α : ℝ} {N₀ : ℕ}

variable {τ τ' : Ledger V K}

structure Updated (b : ℕ) (mate : V → V) (x : Store V K) (D : Decision V K)
    (u : ℤ) (τ τ' : Ledger V K) : Prop where
  valid : Valid b (full D) (move mate x D u).m τ'
  table : τ'.read (move mate x D u).m = raw mate x D u (τ.read x.m)
  operator : τ'.operator (move mate x D u).m = combined mate x D u * τ.operator x.m
  turns : τ'.s.turns b = τ.s.turns b + 1

variable (z₀ : Tier.Move P Y x L D u θ) (p : F ⊆ full D) (a : Valid b F x.m τ)
  (r : Registry x D (compose P.mate x D u) τ.f slots)
  {k₀ k₁ : ℕ}
  (h₀ : Session.Change true τ.s slots (Fintype.card V) b k₀ (⟨s',k₁⟩ : Result (Live V K)))
include z₀ p a r h₀

theorem updated : Updated b P.mate x D u τ ⟨s',after x.m D τ.f⟩ := by
  have e : s'.events = slots ++ τ.s.events := h₀.events
  have t : s'.table true = Queue.apply true slots (τ.s.table true) := h₀.table
  have w : contains (full D) τ.f := fun _ n => p (a.marked n)
  have y : (pending (move P.mate x D u).m (after x.m D τ.f)).Coherent :=
    fun i => (Patch.advance_ok z₀).1.fixed i trivial
  refine ⟨⟨h₀.good,?_,y,kept z₀ w,?_,?_⟩,?_,?_,h₀.turns⟩
  · rw [t]; exact Queue.alt _ a.alt
  · rw [e]; exact bound z₀ p a r
  · intro i j
    change i ∈ s'.events at j
    rw [e] at j
    rcases List.mem_append.mp j with j|j
    · exact remains z₀ (Subset.refl _) (present (Gain.old_full z₀) (r.now _ j))
    exact remains z₀ p (a.past _ j)
  · rw [raw_eq z₀]
    dsimp only [Ledger.read]
    rw [← apply_def y,← apply_def a.cohere,← Arbor.inBasis_mul,factor z₀ w,
      ← r.matrix,Arbor.inBasis_mul,t,Queue.congruence r.order.legal a.alt]
    rfl
  dsimp only [Ledger.operator]
  rw [e,Queue.forward_append,← Matrix.mul_assoc,← Matrix.mul_assoc,r.matrix,factor z₀ w]

end Carry

end
end FastLDMI.Gliding
