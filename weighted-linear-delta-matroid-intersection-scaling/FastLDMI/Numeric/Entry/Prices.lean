import FastLDMI.Numeric.Entry.Local
import FastLDMI.Numeric.Entry.Orient

/-!
# Local prices of the restored pairs

Before orientation, old leaf prices sum to the signed doubled costs.
The new unit edges have opposite prices. The two dummy coordinates
have zero total cost and agree in parity with the old leaf. Only the
first optional coordinate receives the nonnegative digit increment.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry

open Reduction.Padding (attach)

variable {T I K V : Type} {p : Axes T I → ℤ} {A : Mat (Axes T I) K}
    {R : Tree T V} {a : I → V} {B : Finset I} {c : I → ℤ}

/-- Extend a price vector to all three parts of the temporary storage.
The storage is addressed by a sum tag. No temporary matrix is needed. -/
def storagePrice (p : Axes T I → ℤ) : Storage T I → ℤ
  | inl (inl x) => p x
  | inl (inr x) => -p x
  | inr (inl i) => p (inr (inl i))
  | inr (inr i) => -p (inr (inl i))

def storagePos (R : Tree T V) (a : I → V) : Storage T I → V
  | inl (inl x) | inl (inr x) => R.place a x
  | inr (inl i) | inr (inr i) => a i

variable [DecidableEq I]

theorem storage_place (R : Tree T V) (a : I → V) (B : Finset I) (x : Packed T I) :
    storagePos R a (locate B x) = (R.append a).place a x := by
  rcases x with (t|(i|i))|(i|i) <;> simp only [locate] <;> (try split_ifs) <;> rfl

def transferPrice (B : Finset I) (p : Axes T I → ℤ) (x : Packed T I) :=
  storagePrice p (locate B x)

theorem transfer_sum (B : Finset I) (p : Axes T I → ℤ) :
    pairSum (transferPrice B p) = change B (pairSum p) := by
  funext i
  by_cases h : i ∈ B <;>
    simp [transferPrice,pairSum,locate,h,storagePrice,change]
  omega

/-- Compute the incoming increment from the unsigned incoming fee and
the two stored price coordinates. -/
def difference (B : Finset I) (p : Axes T I → ℤ) (c : I → ℤ) (i : I) :=
  c i - pairSum (transferPrice B p) i

def increment (δ : I → ℤ) : Packed T I → ℤ
  | inr (inl i) => δ i
  | _ => 0

def restored (B : Finset I) (p : Axes T I → ℤ) (c : I → ℤ) (x : Packed T I) :=
  transferPrice B p x + increment (difference B p c) x

theorem restored_sum (B : Finset I) (p : Axes T I → ℤ) (c : I → ℤ) :
    pairSum (restored B p c) = c := by
  funext i
  simp only [restored,increment,difference,pairSum]
  omega

theorem difference_nonneg {w : I → ℤ} (matchPrice : pairSum p = change B w)
    (increase : ∀ i, w i ≤ c i) (x : Packed T I) :
    0 ≤ increment (difference B p c) x := by
  rcases x with x|(i|i)
  · exact le_rfl
  · have h := increase i
    simp only [increment,difference,transfer_sum,matchPrice,change]
    split <;> omega
  · exact le_rfl

variable [DecidableEq T] [Field K]

theorem Fits.storage (h : Fits R a A p) (x y : Storage T I)
    (e : Edge (blocks (attach A) (unitPair I K)) x y) :
    (R.metric (storagePos R a x) (storagePos R a y) : ℤ) ≤
      storagePrice p x + storagePrice p y := by
  rcases x with (x|x)|(i|i) <;> rcases y with (y|y)|(j|j) <;>
    simp only [Edge,blocks,unitPair,Reduction.Padding.attach] at e
  all_goals try contradiction
  · exact h x y e
  all_goals
    split at e
    · next same =>
        subst_vars
        simp [storagePrice,storagePos,Tree.metric_self]
    · contradiction

theorem Fits.restored {w : I → ℤ} (h : Fits R a A p)
    (matchPrice : pairSum p = change B w) (increase : ∀ i, w i ≤ c i) :
    Fits (R.append a) a (orient A B) (restored B p c) := by
  intro x y e
  have old := h.storage (locate B x) (locate B y) e
  rw [storage_place,storage_place] at old
  change (R.metric _ _ : ℤ) ≤ transferPrice B p x + transferPrice B p y at old
  exact old.trans (add_le_add
    (le_add_of_nonneg_right (difference_nonneg matchPrice increase x))
    (le_add_of_nonneg_right (difference_nonneg matchPrice increase y)))

end FastLDMI.Numeric.Entry
