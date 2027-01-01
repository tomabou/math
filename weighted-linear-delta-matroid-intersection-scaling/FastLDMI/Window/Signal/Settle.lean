import FastLDMI.Window.Signal.Relay
import FastLDMI.Arms.Finish.Arrays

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

theorem free (p : Tier.Pending P Y x L θ) :
    (Arms.Finish.members v (Motor.opened x)).value.isEmpty = true ↔ Quiet x := by
  rw [List.isEmpty_iff]
  obtain ⟨h,-⟩ := Arms.Finish.members_spec v (Motor.opened x)
  rw [← List.toFinset_eq_empty_iff, h, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i
    cases f : Arbor.below x i with
    | none => rfl
    | some z =>
      obtain ⟨y,g⟩ := z
      exact (h _ (Motor.mem_opened.mpr ⟨p.fixed i,y,g,(below_eq (p.fixed i)).trans f⟩)).elim
  intro h i u
  obtain ⟨-,y,g,q⟩ := Motor.mem_opened.mp u
  rw [h i] at q
  contradiction

/-- Distinguish the ordinary calls that have actually opened a root. -/
def settle (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) (y₀ : Cab V K) (j : ResultOf V K) (u : ℤ) :=
  let f := Motor.work v mate y₀.top j.answer u (y₀.ledger.now y₀.top.m)
  let a := Carry.deposit v β h y₀.ledger y₀.top.m j.answer f.value
  let g := board v u₀ r t y₀ j f.value a.value
  let k := Arms.Finish.members v f.value.burst
  (⟨(k.value.isEmpty,g.value),f.cost+a.cost+g.cost+k.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.jump,.write,.write,.write,.write]⟩ : Result (Bool × Cab V K))

theorem settle_eq (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) (y₀ : Cab V K) (j : ResultOf V K) (u : ℤ) :
    let p := settle v u₀ β h mate r t y₀ j u
    let q := commit v u₀ β h mate r t y₀ j u
    p.value.2 = q.value ∧ p.cost ≤ q.cost + 30*(v.len+1) := by
  let f := Motor.work v mate y₀.top j.answer u (y₀.ledger.now y₀.top.m)
  have w := (Arms.Finish.members_spec v f.value.burst).2.2
  refine ⟨rfl,?_⟩
  simp only [settle,commit,steps,List.length_nil,List.length_cons]
  unfold f at w
  omega

end Signal

end
end FastLDMI.Gliding
