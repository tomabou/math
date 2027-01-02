import NR53.PinTrafficBound
import NR53.FileRows

/-! Only intervals with more than the local row allowance consume a unit of the upper height. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Phys Phys.Reader Phys.Reader.Collect Phys.Roll Wedge Wedge.Spin Wedge.Spin.Fold
open Front
open scoped Classical
variable {F : Type} [Field F] {n H D d : ℕ} {z : Layer F}
  {b : Bands.Stamp n} {i : Fin n} {γ : Fin n → Bool} {lit : Mem Bool}
  {stack₀ stack₁ : List (Bands.Stamp n)}
  {xs ys : List (Slip F (Fin n))} {κ τ : Replace.Packet F} {L : Set (Fin n)}

def tallAt (γ : Fin n → Bool) (H : ℕ) (i : Fin n) (b : Bands.Stamp n) :=
  decide (i ∈ b.1 ∧ H < (Bands.rows γ b.1).card)

def TallOn (γ : Fin n → Bool) (H D : ℕ) (x : List (Bands.Stamp n)) :=
  ∀ i, (x.filter (tallAt γ H i)).length ≤ D

def TallBound {F : Type} (n : ℕ) (γ : Fin n → Bool) (H D : ℕ)
    (xs : List (Slip F (Fin n))) :=
  TallOn γ H D (xs.map Bands.stamp)

theorem TallOn.below (h : TallOn γ H D stack₀) (w : stack₁.Sublist stack₀) :
    TallOn γ H D stack₁ := fun i => (w.filter _).length_le.trans (h i)

theorem TallBound.packed (h : TallBound n γ H D xs) :
    TallBound n γ H D (Fold.fold xs) :=
  TallOn.below h (Collect.Balance.subfold xs)

theorem TallBound.shortened (h : TallBound n γ H D xs) : TallBound n γ H D (broad xs) :=
  TallOn.below h (List.filter_sublist.map _)

def Stature (n : ℕ) (γ : Fin n → Bool) (H D : ℕ) (κ : Replace.Packet F) :=
  ∀ xs, Reduce.Stack n κ xs → TallBound n γ H D xs

theorem stature_of (v : Reduce.Stack n κ xs) (h : TallBound n γ H D xs) :
    Stature n γ H D κ := by
  intro ys r
  unfold TallBound
  rw [Bands.same_shape r.2 v.2 (r.1.symm.trans v.1)]
  exact h

theorem Stature.normalized [DecidableEq F] (v : Stature n γ H D κ)
    (t : Reduce.Peel.Trace n κ τ) : Stature n γ H D τ := by
  obtain ⟨xs,q,r⟩ := t
  exact stature_of r (v _ q).packed.shortened

theorem Stature.bounded (v : Stature n γ H D κ) :
    Stature n γ H D (boundPacket n κ) :=
  fun _ s => v _ s

end NR53.Branched.Rescan.Period
