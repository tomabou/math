import FastLDMI.Window.Epoch.Fare

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Epoch
open Cruise SpanRun Ride Transit Signal Load
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} 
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

variable {z₂ z₃ : Trace (H V)} {A₀ B₀ : Finset (V × V)}

variable [DecidableEq K]

variable {N₁ : Polar.Change V K} {y₂ : Cab V K} {e₀ : Bool}
open Flight (Begin)

variable {d₀ : ℕ} {W : Polar.Change V K} {E₁ : Data (H V) K}

structure License (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) (u : ℤ) : Prop where
  entry : Begin P Y t c θ x L
  positive : 0 ≤ u
  range : u ≤ θ
  legal : ∀ {j y M A D s}, j < u → Trip P Y R t c θ x L j y M A →
    Departure y t s P Y M D 1 (c-j) (θ-j) →
    ProperMotion P y t D ∧ (∀ i, ¬ R i → D.mode i = .off)

structure Road (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (u : ℤ) (b d₀ d : ℕ) (order : List V) (j : ℤ) (E : Data (H V) K) (F : Finset V)
    (y : Store V K) (M : Polar.Change V K) (y₀ : Cab V K) extends
      Ready b Y R t order d y E F y₀ : Prop where
  trip : Trip P Y R t c θ x L j y M (y₀.ledger.operator y.m)
  turns : y₀.ledger.s.turns b + d = d₀
  bound : j ≤ u
  fits : j < u → Fits P Y t (c-j) (θ-j) y M d E F y₀.doc

structure Ended (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (u : ℤ) (b d₀ : ℕ) (order : List V) (j : ℤ) (y₀ : Cab V K) : Prop where
  endAt : ∃ d E F y M, Road P Y R t c θ x L u b d₀ d order j E F y M y₀ ∧
    (j = u ∨ ¬ Stopped y.m (tight y.q y.B) t)

theorem Road.link (p : Road P Y R t c θ x L u b d₀ (d+1) order j₀ E F y M y₀)
    (w : Departure y t s P Y M D 1 (c-j₀) (θ-j₀))
    (r : ProperMotion P y t D) (i₀ : ∀ i, ¬ R i → D.mode i = .off)
    (q : Passage b d P.mate Y R t order y D 1 y₀ y₁)
    (g : Piece P Y R t (c-j₀-1) (θ-j₀-1) (u-j₀-1) (move P.mate y D 1)
      (Tier.moved P.mate y M D 1) b d order E₁ (Gain.full D) y₁ l z W E' y₂) :
    Road P Y R t c θ x L u b d₀ d order (j₀+1+l) E' (Gain.full D) z W y₂ := by
  refine ⟨g.ready,?_,?_,by have := g.bound;omega,?_⟩
  · obtain ⟨A,g₁,g₂⟩ := g.travel
    rw [g₂,q.changed.operator]
    rw [sub_sub,sub_sub] at g₁
    exact (p.trip.shift (actual w r i₀)).follow g₁
  · rw [g.turns,q.changed.turns]
    have := p.turns
    omega
  · intro v₀
    rw [←sub_sub,←sub_sub,←sub_sub,←sub_sub]
    exact g.fits (by omega)

def tripper (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) (c u : ℤ) : ℕ → ℤ → Cab V K → Result (ℤ × Cab V K)
  | 0,j,y => ⟨(j,y),steps [.read,.jump,.read,.read,.write,.write]⟩
  | d+1,j,y =>
    if j = u then ⟨(j,y),steps [
      .read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.read,
      .write,.write]⟩
    else
      let q := Cab.audit v u₀ r t (c-j) y
      if q.value.found then
        ⟨(j,y),q.cost + steps [
          .read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.add,.read,.jump,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩
      else
        let a := Signal.settle v u₀ β h mate r t y q.value 1
        let f := post v u₀ mate t a.value.2 q.value.answer.mode (u-j-1) a.value.1
        let z := tripper v u₀ β h mate r t c u d (j+1+f.value.1) f.value.2
        ⟨z.value,q.cost + a.cost + f.cost + z.cost +
          steps [
            .read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.read,
            .read,.read,.read,.read,.read,.read,.add,.read,.jump,.read,
            .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
            .read,.read,.read,.read,.read,.read,.read,.read,.read,.add,
            .add,.read,.read,.read,.read,.read,.read,.read,.read,.read,
            .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
            .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
            .read,.read,.read,.add,.add,.read,.read,.read,.read,.write]⟩

end Epoch

end
end FastLDMI.Gliding
