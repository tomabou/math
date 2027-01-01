import FastLDMI.Integer
import FastLDMI.SkewCode
import LDMI.Interface

/-!
# Public skew inputs to nonnegative integral pair costs

The intermediate problem is Matoya's compulsory-set parity problem. We use
one additional private index on each side. Both endpoints of each public pair
carry the same natural number up to the original maximum absolute weight.
The resulting objective is twice the loss from the sum of positive weights.
-/

namespace FastLDMI.Reduction
open LDMI Finset
open Skew.CodeGen

set_option synthInstance.maxSize 1500
set_option maxHeartbeats 1000000

abbrev Expanded (n x y : ℕ) (K : Type) := Instance n (x+1) (y+1) K ℚ
abbrev Vtx (n x y : ℕ) := Positions n (x+1) (y+1)
abbrev Parity (n x y : ℕ) (K : Type) := Problem (Vtx n x y) K ℚ
abbrev Selection (n x y : ℕ) := Option (Finset (Vtx n x y))
abbrev Slots (n x y : ℕ) := Fin (slots n (x+1) (y+1))
abbrev Bank (n x y : ℕ) := Slots n x y ⊕ Slots n x y

variable {n x y : ℕ} {K : Type}

/-- The expansion remains linear even when the public ground set is empty. -/
theorem size_bound (n x y : ℕ) :
    Fintype.card (Vtx n x y) ≤ 105 * inputSize n x y := by
  rw [position_count, inputSize]
  omega

theorem aug_size (n x y : ℕ) :
    inputSize n (x+1) (y+1) = inputSize n x y + 2 := by
  unfold inputSize
  omega

theorem aug_size_bound (n x y : ℕ) :
    inputSize n (x+1) (y+1) ≤ 3 * inputSize n x y := by
  unfold inputSize
  omega

variable [Field K]

/-- Required interface of the parity stage. All numerical side conditions are
derived from the public instance and impose no promises on the user. -/
structure Valid (P : Parity n x y K) (W : ℕ) : Prop where
  good : P.Good
  integral : ∀ i, ∃ k : ℕ, k ≤ W ∧ P.c i = (k : ℚ)
  same : ∀ i, P.c (P.f.mate i) = P.c i
  even : P.f.req.card % 2 = 0
  count : P.f.real.card = 2 * (inputSize n x y + 1)

def supply (J : Expanded n x y K) : Parity n x y K :=
  LDMI.Reduction.supply (Slots n x y) J

def answer (J : Expanded n x y K) (g : Selection n x y) : Result n x y :=
  Skew.clean (LDMI.Reduction.answer (Bank n x y) J g)

variable [DecidableEq K]

def problem (I : IntegerInput n x y K) := supply (Skew.augment (asRat I))

theorem valid {I : IntegerInput n x y K} (h : IsSkew I) :
    Valid (problem I) (maxWeight I) := by
  let J := Skew.augment (asRat I)
  refine ⟨LDMI.Reduction.supply_ok _ _ (Skew.good (I := asRat I) h), ?_, ?_, ?_, ?_⟩
  · have public_cost (e : Fin n) : ∃ k : ℕ, k ≤ maxWeight I ∧ J.price e = (k : ℚ) :=
      ⟨_, weight_le I e, asRat_price I e⟩
    have free : ∃ k : ℕ, k ≤ maxWeight I ∧ (0 : ℚ) = k := ⟨0, Nat.zero_le _, by simp⟩
    change ∀ i : Vtx n x y, ∃ k : ℕ, k ≤ maxWeight I ∧ LDMI.Reduction.endpoint J i = (k : ℚ)
    rintro (((((_|_)|_)|((_|_)|_))|_)|_) <;> first | exact free | exact public_cost _
  · rintro (((((_|_)|_)|((_|_)|_))|((_|_)|_))|(_|_)) <;> rfl
  · change (LDMI.Reduction.required (Bank n x y) J).card % 2 = 0
    simp only [LDMI.Reduction.required, Side.pick, card_disjSum, card_empty,
      LDMI.Reduction.extra_card]
    omega
  · have e := (LDMI.Reduction.sizes (Bank n x y) J).2.1
    simp only [Fintype.card_fin] at e
    exact e.trans (by unfold inputSize; omega)

theorem recover {I : IntegerInput n x y K} (h : IsSkew I)
    {g : Selection n x y} (s : (problem I).Spec g) :
    IntegerSpec I (answer (Skew.augment (asRat I)) g) :=
  integer_recover h (LDMI.Reduction.answer_spec (Bank n x y) _
    (Skew.good (I := asRat I) h) (LDMI.Reduction.supply_spec (Slots n x y) _ s))

/-- Keep the expanded input in a reference for recovery. The second output
is the concrete matrix, frame and cost array passed to the parity solver. -/
def front (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Code (arithmetic K ℚ) (fun I : Instance n x y K ℚ =>
      (Skew.augment I, supply (Skew.augment I))) := by
  let keep : Code (arithmetic K ℚ) (@id (Expanded n x y K)) := .atom .skip
  let transform := (LDMI.Compile.transform (grid K ℚ n (x+1) (y+1))).code
  let p := (grow K ℚ n x y).code.seq (keep.pair transform)
  exact p

/-- Transform the parity answer into a public set and two private witnesses. -/
def back (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Code (arithmetic K ℚ)
      (fun z : Expanded n x y K × Selection n x y => answer z.1 z.2) := by
  let p := (LDMI.Compile.answer (grid K ℚ n (x+1) (y+1))).code.seq (shrink K ℚ n x y).code
  exact p

/-- Total work including the reference projections and sequential composition.
Both transforms use only the closed instruction set of LDMI.Code. -/
def overhead : ℕ := 200000 * 312^2

theorem front_back_bound (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    (front K n x y).bound + (back K n x y).bound + 7 ≤ overhead * inputSize n x y ^ 2 := by
  let m := scale K ℚ n x y
  let m' := scale K ℚ n (x+1) (y+1)
  have h : m'.size ≤ 3 * m.size := by
    change 312 * inputSize n (x+1) (y+1) ≤ 3 * (312 * inputSize n x y)
    have := aug_size_bound n x y
    omega
  have h2 : m'.size ^ 2 ≤ 9 * m.size ^ 2 := by
    have v := Nat.pow_le_pow_left h 2
    simpa only [Nat.mul_pow] using v
  have h1 : m'.size ≤ m'.size ^ 2 := by
    simpa using Nat.pow_le_pow_right m'.pos (by decide : 1 ≤ 2)
  have hp : 0 < m.size ^ 2 := Nat.pow_pos m.pos
  have a := (grow K ℚ n x y).work
  have b := (LDMI.Compile.transform (grid K ℚ n (x+1) (y+1))).work
  have c := (LDMI.Compile.answer (grid K ℚ n (x+1) (y+1))).work
  have d := (shrink K ℚ n x y).work
  change _ ≤ 3500 * m.size^2 at a
  change _ ≤ 15000 * m'.size^2 at b
  change _ ≤ 2300 * m'.size^1 at c
  change _ ≤ 700 * m.size^2 at d
  rw [pow_one] at c
  have e : overhead * inputSize n x y ^ 2 = 200000 * m.size ^ 2 := by
    simp only [overhead, m, Scale.size, scale, Dimensions.limit, Nat.mul_pow, Nat.mul_assoc]
  rw [e]
  unfold front back
  rw [Code.bound, Code.bound, Code.bound, Code.bound]
  omega

end FastLDMI.Reduction
