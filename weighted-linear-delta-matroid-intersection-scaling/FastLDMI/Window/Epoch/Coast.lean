import FastLDMI.Window.Load.Charge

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

variable {z₂ z₃ : Trace (H V)} {A₀ B₀ : Finset (V × V)}

variable [DecidableEq K]

variable {N₁ : Polar.Change V K} {y₂ : Cab V K} {e₀ : Bool}
open Flight (Begin)

def coast (v : Axis V) (u₀ : Axis (H V)) (mate : V → V)
    (t : Finset V) (y₁ : Cab V K) (a : V → Star.Kind) (u : ℤ) :=
  let j := Alarm.schedule v y₁.top a y₁.doc.trace (y₁.ledger.now y₁.top.m) u
  let k := Cargo.ship v u₀ mate t y₁ a j.value.1 j.value.2
  (⟨(j.value.2,k.value),j.cost+k.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result (ℤ × Cab V K))

theorem coast_ok (v : Axis V) (u₀ : Axis (H V)) (κ : ℕ)
    (o₁ : Open P Y R t c θ x L a y₁.doc.trace)
    (p : Ready b Y R t order d x (display x t) F y₁)
    (m : ∀ i, i ∈ F ↔ a i = .full) (u₁ : 0 ≤ u) (u₂ : u ≤ θ) :
    let k := coast v u₀ P.mate t y₁ a u
    let l := k.value.1
    let y₂ := k.value.2
    ∃ y M f, Journey P Y R t c θ x L a f l F b d order y₁ y M y₂ ∧
      l ≤ u ∧ (l < u → Tight P Y t (c-l) (θ-l) y M (display y t) y₂.doc) ∧
      (∀ i, y₂.doc.clerk.burst i = false) ∧
      y₂.ledger.s = y₁.ledger.s ∧ spent v.len b κ y₂ = spent v.len b κ y₁ ∧
      k.cost + capital b (display y t) y t (c-l) y₂ ≤
        240000*(Carry.price b+v.len.log2+1)*(v.len+1+(Alarm.passed x a l).card)+
          1040*(v.len+1)+capital b (display x t) x t c y₁+40 := by
  let j := Alarm.schedule v y₁.top a y₁.doc.trace (y₁.ledger.now y₁.top.m) u
  have h : Alarm.Stop x a y₁.doc.trace j.value.1 u j.value.2 ∧
      j.cost ≤ 240000*(Carry.price b+v.len.log2+1)*(v.len+1+(Alarm.passed x a j.value.2).card) := by
    unfold j
    rw [p.top]
    exact Alarm.schedule_ok v o₁ p.probes u₁
  obtain ⟨y,M,g,w,r⟩ := journey v u₀ κ o₁ h.1.pass (h.1.bound.trans u₂) p m
  have q := (Cargo.ship_ok v u₀ P.mate t p.top a j.value.1 j.value.2).1
  dsimp only [coast,steps,List.length_nil,List.length_cons]
  refine ⟨y,M,_,g,h.1.bound,fun t₀ => tight_end o₁ h.1 t₀ g,?_,?_,w,?_⟩
  · change ∀ i, (Cargo.ship v u₀ P.mate t y₁ a j.value.1 j.value.2).value.doc.clerk.burst i = false
    rw [q]
    exact fun _ => rfl
  · change (Cargo.ship v u₀ P.mate t y₁ a j.value.1 j.value.2).value.ledger.s = _
    rw [q]
    rfl
  rw [Nat.add_right_comm _ 40,add_assoc j.cost]
  exact Nat.add_le_add_right ((Nat.add_le_add h.2 r).trans (by rw [←Nat.add_assoc _ (1040*_)])) _

end Epoch

end
end FastLDMI.Gliding
