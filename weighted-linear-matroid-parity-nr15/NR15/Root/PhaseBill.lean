import NR15.Root.PhasePlan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}

variable {R₀ G₀ G₁ k₀ k₁ : ℕ} {U₀ U₁ : Finset I}
    {D₁ D₂ : Factors F} {flag : Bool}

variable {W₀ : Finset I} {P : Pair F} {y₂ : Answer} {G R k l' : ℕ}

open NR15.Root.Mileage (Scale)
variable {V : Finset I} {N K₀ : ℕ} {H : Finset J}

variable {z z' ℓ ℓ' r r' : ℕ}

open Real NR15.Cost
variable {bill d : ℕ}

variable {L : ∀ i, Y i → Finset I} {owner : I → J}
  {M₀ : Type} [AddCommGroup M₀] [Module F M₀] {u : ∀ i,Y i → M₀}
  {raw : J → Finset I → M₀} {mass : J → ℕ}

variable (p : Plan F owner raw u L rank mass d R G)
    (s₀ : Scale N R G ε)
    (x₀ : Progress M W U U₀ o a c rank γ id v N R G ε
      (Slots.thin mass (selectGate d R G)) P z r bill)
include p s₀ x₀

theorem Progress.wide (h : R ≤ G^5) :
    (R:ℝ)*√(G:ℝ)+√(R:ℝ)*r ≤
      5*rootRate d 0 R G + √(R:ℝ)*(Slots.join owner L a).card := by
  have c : ∑ i, mass i ≤ 1*R := by have := p.budget; omega
  have q := Slots.rc3 s₀.pos.le s₀.rounds (s₀.cap.trans (by omega)) x₀.capNow c p.dict
    p.weights x₀.walk h
  norm_num at q
  exact q

theorem Progress.cost :
    (bill:ℝ) ≤ 4096*Mileage.unit N R ε*budget d R G (Slots.join owner L a).card := by
  have u := allowance s₀ (x₀.walk.charged p.dict p.pay) x₀.capNow
    (x₀.walk.weighted p.dict p.weights) (Progress.wide p s₀ x₀)
  refine (x₀.bound_bill s₀.rounds).trans ?_
  have t := mul_le_mul_of_nonneg_left u (Mileage.unit_nonneg N R ε)
  linarith only [t]

omit x₀ in
theorem prepared (r : 2*black v+1 ≤ R) (m : 2*total v+1 ≤ N) :
    Settings N R G ε v (Slots.thin mass (selectGate d R G)) :=
  p.settings s₀ ⟨s₀.rounds,s₀.ample,r⟩ m

end NR15.Root.Board.Phase
