import FastLDMI.Arms.DNS.Procedure
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Unique output and time, without preconditions on the matrix -/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}
variable [Fintype V] [DecidableEq K]
    {P Q L R : List (Site V K)} {m' : ℕ} {c : Measured (Fork V K)}


def FixedFresh (d : Axis V) (h : V → V) (B : Matrix V V K) (k n : ℕ) :=
  ∀ {s P Q m l}, m < n → Fresh d h B k s P m → Fresh d h B k s Q l → P = Q ∧ m = l

def FixedChain (d : Axis V) (h : V → V) (B : Matrix V V K) (k n : ℕ) :=
  ∀ {xs mate v s T P Q m l}, m < n → Chain d h B k xs mate v s T P m →
    Chain d h B k xs mate v s T Q l → P = Q ∧ m = l

omit [Fintype V] in
theorem fixed (d : Axis V) (h : V → V) (B : Matrix V V K) (k n : ℕ) :
    FixedFresh d h B k n ∧ FixedChain d h B k n := by
  induction n with
  | zero => simp [FixedFresh,FixedChain]
  | succ n ih =>
    have t : 0 < startFee := by decide
    have y : 0 < recurseFee := by decide
    constructor
    · intro s P Q m l a p q
      cases p with
      | empty =>
        cases q with
        | empty => exact ⟨rfl,rfl⟩
        | init e => simp [order] at e
      | init e z =>
        cases q with
        | empty => simp [order] at e
        | init f w =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj (e.symm.trans f)
          obtain ⟨rfl,rfl⟩ := ih.2 (by omega) z w
          exact ⟨rfl,rfl⟩
    intro xs mate v s T P Q m l a p q
    cases p with
    | leaf b =>
      cases q with
      | leaf => exact ⟨rfl,rfl⟩
      | split => omega
    | split c e u v₁ w₁ =>
      cases q with
      | leaf => omega
      | split _ f z v₂ w₂ =>
        cases e
        cases f
        obtain ⟨rfl,rfl,rfl⟩ := u.same z
        obtain ⟨rfl,rfl⟩ := ih.1 (by omega) v₁ v₂
        obtain ⟨rfl,rfl⟩ := ih.2 (by omega) w₁ w₂
        exact ⟨rfl,rfl⟩

omit [Fintype V] in
theorem Fresh.same (p : Fresh d h B k s P m) (q : Fresh d h B k s Q n) :
    P = Q ∧ m = n := (fixed d h B k (m+1)).1 (Nat.lt_succ_self _) p q

end FastLDMI.Arms.DNS
