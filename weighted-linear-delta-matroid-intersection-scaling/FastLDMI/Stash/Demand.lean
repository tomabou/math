import FastLDMI.Ridge.Main
import FastLDMI.Shade.Count
import FastLDMI.Meter.High

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing


/-- Data used only to account for intervals on an ancestor path.
The most recent fork is at the front of the list. -/
structure Trace (V : Type) where
  scope : Finset V
  len : ℤ
  price : ℤ

def snap (o : Event V K) : Trace V := ⟨o.scope,o.len,o.low.q o.hub⟩

def heat : List (Trace V) → ℤ → ℕ
  | [], _ => 0
  | o::s, p => Parcel.bill o.price (o.price+2*o.len) (p+o.len) + heat s (p+o.len)

def Ready (D : Finset V) (M a : ℕ) (r : List (Trace V)) :=
  ∀ o ∈ r, M < o.scope.card ∧ o.scope.card ≤ a ∧ (o.scope ∩ D).Nonempty

/-- A demand selects disjoint intervals of the path. Each one can
choose an independent price and upper bound for its scope sizes. -/
inductive Demand (D : Finset V) (M : ℕ) : List (Trace V) → ℕ → Prop
  | nil : Demand D M [] 0
  | skip {o r n} (tail : Demand D M r n) : Demand D M (o::r) n
  | claim {r s n a d p} (pos : 0 < a) (ok : Ready D M a r)
      (bill : a*d ≤ M^3*(heat r p-4)) (tail : Demand D M s n) :
      Demand D M (r++s) (d+n)

variable {X Y Z : List (Trace V)} {e : Trace V}

omit [Fintype V] in
theorem empty (D : Finset V) (M : ℕ) (X : List (Trace V)) : Demand D M X 0 := by
  induction X with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

omit [Fintype V] in
theorem heat_le (X : List (Trace V)) (p : ℤ) : heat X p ≤ X.length := by
  induction X generalizing p with
  | nil => simp [heat]
  | cons o X ih =>
    rw [heat,List.length_cons]
    have := ih (p+o.len)
    unfold Parcel.bill; split <;> omega

omit [Fintype V] in
theorem Demand.finite (h : Demand D M X n) : n ≤ M^3*X.length := by
  induction h with
  | nil => simp
  | skip _ ih => rw [List.length_cons,mul_add]; omega
  | @claim X Y n a d p pos _ bill _ ih =>
    rw [List.length_append,mul_add]
    exact Nat.add_le_add ((Nat.le_mul_of_pos_left d pos).trans
      (bill.trans (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans (heat_le ..))))) ih

def debt (D : Finset V) (M : ℕ) (X : List (Trace V)) :=
  sSup {n | Demand D M X n}

omit [Fintype V] in
theorem paid (D : Finset V) (M : ℕ) (X : List (Trace V)) :
    Demand D M X (debt D M X) := by
  have t : Set.Nonempty {n | Demand D M X n} := ⟨0,empty ..⟩
  exact Nat.sSup_mem t ⟨_,fun _ a => Demand.finite a⟩

omit [Fintype V] in
theorem Demand.le (h : Demand D M X n) : n ≤ debt D M X :=
  le_csSup (show BddAbove {n | Demand D M X n} from ⟨_,fun _ a => Demand.finite a⟩) h


end
end FastLDMI.Stash
