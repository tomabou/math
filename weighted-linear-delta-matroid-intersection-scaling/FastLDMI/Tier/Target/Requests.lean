import FastLDMI.Tier.RestorePrice.Contact

/-! # Old readings to be restored at a single recursion level -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}




structure Words (V : Type) where
  row : V → V → V
  rate : V → V → ℤ

abbrev Slots (V : Type) := V → Option (V × V)

variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}


def Required (ξ : Base V K) (α : RestorePrice.Jobs V K) (h j : V) :=
  ξ.mate j ≠ j ∧ ∃ i, α.key i = h ∧ ξ.mate i ≠ i ∧ (α.tip i).A j i ≠ 0

structure Frame (ξ : Base V K) (α : RestorePrice.Jobs V K) (η : Words V) : Prop where
  rows : ∀ i j, ξ.mate i ≠ i → ξ.mate j ≠ j →
    ξ.reads (η.row (α.key i) j) i = (α.tip i).A j i
  costs : ∀ i j, ξ.mate i ≠ i → ξ.mate j ≠ j →
    η.rate (α.key i) j = (α.tip i).q j
  disjoint : ∀ ⦃h j h' j'⦄, Required ξ α h j → Required ξ α h' j' →
    η.row h j = η.row h' j' → h = h' ∧ j = j'

def Covers (ξ : Base V K) (α : RestorePrice.Jobs V K) (D : List (V × V)) (i : V) :=
  ∀ j, Required ξ α (α.key i) j → (α.key i,j) ∈ D

structure Whole (ξ : Base V K) (α : RestorePrice.Jobs V K) (D : List (V × V)) : Prop where
  sound : ∀ ⦃h j⦄, (h,j) ∈ D → Required ξ α h j
  close : ∀ ⦃h j j'⦄, (h,j) ∈ D → Required ξ α h j' → (h,j') ∈ D

structure Loaded (σ : V → V) (D : List (V × V)) (u : Slots V) : Prop where
  slots : ∀ ⦃i h j⦄, u i = some (h,j) → σ i = i ∧ (h,j) ∈ D
  full : ∀ ⦃h j⦄, (h,j) ∈ D → ∃ i, u i = some (h,j)

theorem Required.axis (v : Required ξ α h j) : ξ.mate j ≠ j := v.1

theorem Required.real (v : Required ξ α h j) (g : Clean ξ.mate α.key) :
    ξ.mate h ≠ h := by
  obtain ⟨_,i,r,a,_⟩ := v
  rw [←r]; exact CleanTag g a

theorem Required.witness (v : Required ξ α h j) :
    ∃ i, α.key i = h ∧ ξ.mate i ≠ i := by
  obtain ⟨_,i,r,a,_⟩ := v
  exact ⟨i,r,a⟩

theorem Whole.consume (v : Whole ξ α D₀) (w : Loaded ξ.mate D₀ σ₀)
    (e : σ₀ i = some (h,j)) : Required ξ α h j := v.sound (w.slots e).2
end
end FastLDMI.Tier.Target
