import FastLDMI.Window.Alarm.Stop

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Load
open Cruise SpanRun Ride Transit Signal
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

/-- Classify the strictly positive sums before the actual paid step.
A newly eligible equality has positive sum immediately before that step. -/
def pressure (x : Store V K) (z₁ : Trace (H V)) :=
  (univ : Finset (V × V)).filter fun r =>
    z₁.on (inl r.1) ∧ 0 < x.q r.1 + x.q r.2

def fresh (z₁ z₂ : Trace (H V)) :=
  univ.filter fun i => z₂.on (inl i) ∧ ¬ z₁.on (inl i)

def available (x : Store V K) (z₁ z₂ : Trace (H V)) :=
  pressure x z₁ ∪ fresh z₁ z₂ ×ˢ (univ : Finset V)

theorem mem : (i,j) ∈ pressure x z₁ ↔ z₁.on (inl i) ∧ 0 < x.q i + x.q j := by
  simp [pressure]

theorem allows (z₁ : Trace (H V)) (u : z₂.on (inl i))
    (h₁ : 0 < x.q i + x.q j) : (i,j) ∈ available x z₁ z₂ := by
  by_cases p : z₁.on (inl i)
  · exact mem_union_left _ (mem.mpr ⟨p,h₁⟩)
  exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,u,p⟩,mem_univ _⟩)

theorem fresh_le (z₁ z₂ : Trace (H V)) : (fresh z₁ z₂).card ≤ lostOn z₂ z₁ := by
  apply card_le_card_of_injOn (fun i => inl (β:=V) i)
  · intro i h
    obtain ⟨_,u,e⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨Cost.on.mpr u,Cost.on.not.mpr e⟩
  exact fun _ _ _ _ n => Sum.inl.inj n

theorem bound (x : Store V K) (z₁ : Trace (H V)) :
    (pressure x z₁).card ≤ Fintype.card V * Fintype.card V :=
  by simpa using card_le_univ (pressure x z₁)

theorem budget (e : Disjoint A₀ B₀) (p : A₀ ⊆ available x z₁ z₂)
    (r₀ : B₀ ⊆ available x z₁ z₂) :
    A₀.card + B₀.card ≤ (pressure x z₁).card + lostOn z₂ z₁ * Fintype.card V := by
  rw [← card_union_of_disjoint e]
  refine (card_le_card (union_subset p r₀)).trans ((card_union_le ..).trans ?_)
  rw [card_product,card_univ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (fresh_le _ _)) _

end Load

end
end FastLDMI.Gliding
