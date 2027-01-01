import FastLDMI.Window.Epoch.Fits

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
  {x y z : Store V K}  {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} 
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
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

def post (v : Axis V) (u₀ : Axis (H V)) (mate : V → V)
    (t : Finset V) (y₁ : Cab V K) (a : V → Star.Kind) (u : ℤ) (e₀ : Bool) : Result (ℤ × Cab V K) :=
  if e₀ then
    let k := coast v u₀ mate t y₁ a u
    ⟨k.value,k.cost + steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩
  else ⟨(0,y₁),steps [.read,.jump,.read,.read,.write,.write]⟩

def premium (n b : ℕ) := 240000*(Carry.price b+n.log2+1)

variable (v : Axis V) (u₀ : Axis (H V)) (κ : ℕ)
    (w : Departure x t s P Y L D 1 c θ)
    (q : Begin P Y t (c-1) (θ-1) (move P.mate x D 1) N₁)
    (a₂ : Accounting E (display (stage P.mate x D 1) t) x (move P.mate x D 1)
      t F D y₀.doc y₁.doc)
    (p : Passage b d P.mate Y R t order x D 1 y₀ y₁)
    (h : Fits P Y t c θ x L (d+1) E F y₀.doc)
    (i₀ : ∀ i, ¬ R i → D.mode i = .off) (r₂ : ProperMotion P x t D)
    (h₀ : e₀ = true ↔ Quiet (stage P.mate x D 1))
    (u₁ : 0 ≤ u) (u₂ : u ≤ θ-1)
include v u₀ κ w q a₂ p h i₀ r₂ h₀ u₁ u₂

theorem post_ok :
    let z := move P.mate x D 1
    let E₁ := display (stage P.mate x D 1) t
    let k := post v u₀ P.mate t y₁ D.mode u e₀
    let y₂ := k.value.2
    ∃ E' y M i, Piece P Y R t (c-1) (θ-1) u z N₁ b d order E₁ (Gain.full D) y₁
        k.value.1 y M E' y₂ ∧
      gauge E' y t (Gain.full D) y₂.doc + i ≤ gauge E x t F y₀.doc ∧
      spent v.len b κ y₂ = spent v.len b κ y₁ ∧
      k.cost + capital b E' y t (c-1-k.value.1) y₂ ≤
        capital b E₁ z t (c-1) y₁ + premium v.len b * (v.len+1+i) + 1040*(v.len+1)+60 := by
  dsimp only [post]
  split
  next h₁ =>
    have e := h₀.mp h₁
    obtain ⟨j₁,g₁⟩ := Signal.expose w e q a₂.applied p r₂ i₀
    obtain ⟨y,M,f,j,g,k₁,v₁,r₁,r₀,p₁⟩ := coast_ok v u₀ κ j₁ g₁
      (fun i => Gain.mem_full) u₁ u₂
    refine ⟨_,_,_,_,⟨j.ready,⟨_,j.plain.trip,j.turns⟩,g,?_,r₁,j.plain.route.names⟩,
      Load.charge w e a₂ j₁ v₁ j,r₀,?_⟩
    · intro l₀
      have u₃ := Load.weak w e v₁ j
      rw [sub_sub,sub_sub]
      apply h.next (u₃.trans a₂.weak)
      intro k
      rw [←sub_sub,←sub_sub]
      exact ⟨fun n => (n.recede v w a₂ (fun _ => j₁.force)).not_ge (k.trans u₃), k₁ l₀⟩
    rw [←next_table w e]
    dsimp only [steps,List.length_cons,List.length_nil,premium]
    omega
  next h₁ =>
    have k : clock (display (stage P.mate x D 1) t) (move P.mate x D 1) t
        (Gain.full D) y₁.doc < clock E x t F y₀.doc := by
      by_contra! n
      exact h₁ (h₀.mpr (unopened w v (a₂.steady n).2.1))
    refine ⟨_,_,_,0,⟨p.ready,⟨1,.zero,(Matrix.one_mul _).symm⟩,u₁,?_,rfl,rfl⟩,
      Load.held a₂,rfl,?_⟩
    · intro
      rw [sub_zero,sub_zero]
      exact h.next k.le fun n => (k.not_ge n).elim
    dsimp only [steps,List.length_cons,List.length_nil]
    rw [sub_zero]
    omega

end Epoch

end
end FastLDMI.Gliding
