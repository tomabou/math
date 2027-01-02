import NR15.Root.PhaseProgress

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
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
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

theorem sqrt_limit (s : Scale N R G ε) :
    √(R:ℝ)*G ≤ (R:ℝ)*√(G:ℝ) := by
  have h := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr s.cap))
    (show 0 ≤ √(R:ℝ)*√(G:ℝ) by positivity)
  rw [mul_assoc,Real.mul_self_sqrt (by positivity),mul_right_comm,
    Real.mul_self_sqrt (by positivity)] at h
  exact h

def budget (d R G k : ℕ) := rootRate d 0 R G + √(R:ℝ)*k

theorem allowance {i : ℕ} (q : Scale N R G ε) (small : i ≤ k) (cap : ℓ ≤ G)
    (z₀ : z ≤ k) (w : R ≤ G^5 →
      (R:ℝ)*√(G:ℝ)+√(R:ℝ)*r ≤ 5*rootRate d 0 R G + √(R:ℝ)*k) :
    Mileage.load R G (i*2+ℓ*2) + √(R:ℝ)*advanceWeight R G z r ℓ ≤ 16*budget d R G k := by
  have u := rate_setup d G q.pos.le (le_refl (0:ℝ))
  have v := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap)
    (sqrt_nonneg (R:ℝ))).trans (sqrt_limit q)
  have c := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) (sqrt_nonneg (R:ℝ))
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z₀) (sqrt_nonneg (R:ℝ))
  have p : 0 ≤ (R:ℝ)*√(G:ℝ) := by positivity
  have e : 0 ≤ √(R:ℝ)*k := by positivity
  unfold budget Mileage.load advanceWeight Mileage.count
  split_ifs with a b
  · push_cast
    linarith only [u,v,c,p,e]
  · push_cast
    linarith only [u,v,c,h,p,e]
  · push_cast
    linarith only [u,v,c,w (not_lt.mp b),p,e]

variable {L : ∀ i, Y i → Finset I} {owner : I → J}
  {M₀ : Type} [AddCommGroup M₀] [Module F M₀] {u : ∀ i,Y i → M₀}
  {raw : J → Finset I → M₀} {mass : J → ℕ}

structure Plan (F : Type) [Field F] {M₀ : Type} [AddCommGroup M₀] [Module F M₀]
    (owner : I → J) (raw : J → Finset I → M₀) (u : ∀ i,Y i → M₀)
    (L : ∀ i, Y i → Finset I) (rank : ∀ i,Y i → ℕ) (mass : J → ℕ) (d R G : ℕ) : Prop where
  budget : 16 * ∑ i, mass i ≤ R
  dict : Slots.Dictionary F owner raw u L rank
  pay : ∀ i y, 0 < rank i y → (L i y).Nonempty
  weights : ∀ i ∈ Slots.thin mass (selectGate d R G), ∀ y, rank i y = (L i y).card

theorem Plan.settings (p : Plan F owner raw u L rank mass d R G)
    (s : Scale N R G ε) (q : Limit R G v) (m : 2*total v+1 ≤ N) :
    Settings N R G ε v (Slots.thin mass (selectGate d R G)) := by
  refine ⟨s,q,m,fun h b => ?_⟩
  have x : Slots.Medium d R G mass := ⟨s.ample,h,b,p.budget⟩
  rw [x.gate_eq]
  exact Slots.few d x.pos x.budget

end NR15.Root.Board.Phase
