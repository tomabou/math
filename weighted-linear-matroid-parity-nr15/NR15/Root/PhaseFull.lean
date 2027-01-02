import NR15.Root.StockRepeat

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


def surrogate (N : ℕ) (ε : ℝ) (x : Input F) :=
  Mileage.costs x.1.1 x.1.2 ((N-1)/2) (via x.2.1.1 x.2.2.1.1 x.2.1.2).1
    (Port.width x.2.2.1.2) (via x.2.1.1 x.2.2.2.1 x.2.1.2).1
    (x.1.1-1) (2*((N-1)/2)) ε

def fullCharge (N : ℕ) (ε : ℝ) (x : Input F) :=
  max (charge ε x) (surrogate N ε x)

theorem full_sizes {o m q u b t : ℕ} (h : Mileage.Sizes N R G o m q u b t) :
    Mileage.Sizes N R G ((N-1)/2) m q u (R-1) (2*((N-1)/2)) := by
  have := h.room
  have := h.dark
  exact ⟨by omega,by omega,le_rfl,h.now,h.compact,h.fit,h.cap,h.width⟩

variable {z r : ℕ}
variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
include s₀

theorem Step.carry_full (e : Scale N R G ε) (o₀ : 2*total v+1 ≤ N)
    (lim : Limit R G v) (u : Sound M W U U₀ o a c rank γ id v R G P)
    (x : tight R G v P) (cap : y₁.1 ≤ G)
    (k : G^8 < R → (changes o b).card*2 + y₁.1*2 ≤ K₀)
    (y : R ≤ G^8 → G^5 < R → rankBase R H)
    (p : PaidUp N R G ε z (thin H c a) P r K₀) :
    let x₀ := plea R G v P y₁
    PaidUp N R G ε (z+increment R G H a b)
      (if resetHere (inputCheck x₀) then 0 else thin H c b)
      (outcome x₀).2.2 (r+fullCharge N ε x₀) K₀ := by
  intro x₀
  unfold fullCharge
  rcases le_total (surrogate N ε x₀) (charge ε x₀) with w|w
  · rw [max_eq_left w]
    exact s₀.carry e o₀ lim u x cap k y p
  rw [max_eq_right w]
  have h := Mileage.total_bound (full_sizes (s₀.meter e o₀ lim u)) (s₀.quota lim u x cap k y) e
    (s₀.debit R G H)
  rw [s₀.size_now] at h
  change PaidUp _ _ _ _ _ _ _ (r+Mileage.costs R G ((N-1)/2) (via v P.1.1 y₁).1
    (Port.width P.1.2) (via v P.2.1 y₁).1 (R-1) (2*((N-1)/2)) ε) _
  have q : (outcome x₀).2.2.1.1.1 = P.1.1.1+1 := s₀.one
  unfold PaidUp holdCost invoice at p ⊢
  rw [q,Mileage.use_add,s₀.size_now]
  unfold increment x₀
  push_cast
  linarith only [h,p]


end NR15.Root.Board.Phase
