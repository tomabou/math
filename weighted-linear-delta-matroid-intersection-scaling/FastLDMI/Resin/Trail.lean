import FastLDMI.Jet.Issue

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Resin
open Global.Finder Jet
noncomputable section

variable {V K : Type} [Field K] {i j h k : V} {x : V → K}
    {s : Slots V} {q : V → ℤ} {J : List V} {u : Record V K}
    {l m n a b : ℕ} {z y : Rod V K} {D E : List (Rod V K)}


/-- One entry of the previously computed instruction list. A missing
destination still transports the current relation through the pivot. -/
structure Note (V K : Type) where
  arm : Option V
  key : ℕ
  coeff : K
  jump : K

/-- The source bank is described by its action on an input vector.
The open and closed prefix tests are used solely in the proof. -/
structure Layout (V K : Type) where
  slots : Slots V
  q : V → ℤ
  src : (V → K) → ℕ → K
  price : ℕ → ℤ
  past : V → (V → K) → Prop
  done : V → (V → K) → Prop

variable {O : Layout V K} {e : Note V K} {W T : List (Note V K)}
    {R S : (V → K) → Prop}

def Has (W : List (Note V K)) (i : V) := ∃ e ∈ W, e.arm = some i

@[simp] theorem at_head : Has (e::W) i ↔ e.arm = some i ∨ Has W i := by simp [Has]
@[simp] theorem not_nil : ¬Has ([] : List (Note V K)) i := by simp [Has]

def alive (O : Layout V K) (i : V) := ∃ x, O.done i x ∧ x i ≠ 0

def tint (O : Layout V K) :=
  ∀ x : V → K, ∀ k t, O.src (Drift.shade O.q t x) k ≠ 0 → t = O.price k

structure Link (O : Layout V K) (R S : (V → K) → Prop)
    (e : Note V K) (a b : ℕ) : Prop where
  key : e.key = a
  shrink : ∀ x, S x → R x
  jump : ∀ x, S x → O.src x a = e.jump * O.src x b
  visible : ∀ i, e.arm = some i → R = O.past i ∧ S = O.done i ∧
    (∀ x, R x → (S x ↔ x i = e.coeff * O.src x a)) ∧
    (e.coeff ≠ 0 → alive O i) ∧
    (∀ x, S x → S (Drift.shade O.q (O.q i) x))

inductive Trail (O : Layout V K) : ((V → K) → Prop) → ℕ → List (Note V K) → Prop
  | nil {R a} : Trail O R a []
  | cons {R S e a b W} : Link O R S e a b → Trail O S b W →
    (∀ i, e.arm = some i → ∀ j, Has W j → O.slots.height j < O.slots.height i) →
    Trail O R a (e::W)

theorem Trail.back (d : Trail O R a W) (t : Has W i) (m : O.done i x) : R x := by
  induction d with
  | nil => exact False.elim (not_nil t)
  | cons e _ _ ih =>
    apply e.shrink
    rcases at_head.mp t with y|y
    · rwa [(e.visible i y).2.1]
    exact ih y


end
end FastLDMI.Resin
