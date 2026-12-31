import NR53.BundleQueryTotal
import NR53.BundleAddCost

/-! The cost of the initial pass is the true adjacency expense multiplied by one unit of history access. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {ZZ : I → Pause F} {A₂ : I → Sides} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
variable {Z : I → Mem Bool} {A₁ : I → Inbox} {c₀ : X → Reserve.Config F}
variable {v₀ : X → Badge} {r₀ : X → Mem ℕ} {e₀ : X → Reserve.Event} {b₂ : X → Mem Bool}
  {h₀ : X → Inbox} {y₂ : X → ℕ} {b₃ : X → Data F} {m₂ : X → Splice.Settings F}

def volume (q : Index) (h : Splice.Settings F) (y : Mem Bool) (d : Ids) :=
  NR53.Tape.expense d (quantity q h.1.2 y)

def loadPrice (z : Pause F) (h : Splice.Settings F) (ℓ : ℕ) (y : Mem Bool) (d : Ids) :=
  (volume z.1.2.1 h y d+1)*scaleProbe z.1.1 h ℓ

def intakePrice (z : Pause F) (f : LineUp F) (h : Splice.Settings F) (ℓ : ℕ)
    (y : Mem Bool) (d : Ids) (t j : ℕ) :=
  lineTime h f ℓ t j + 1 + loadPrice z h ℓ y d

theorem cost_factor (p : Tablet F) (q : Index) (h : Splice.Settings F) (ℓ : ℕ)
    (y : Mem Bool) (d : Ids) : costList p q h ℓ y d = volume q h y d * scaleProbe p h ℓ := by
  unfold volume costList NR53.Tape.expense response
  rw [Finset.sum_mul]

theorem volume_floor (q : Index) (h : Splice.Settings F) (y : Mem Bool) (d : Ids) :
    d.1 ≤ volume q h y d := by
  have e (i : ℕ) (_ : i ∈ Finset.range d.1) : 1 ≤ quantity q h.1.2 y (d.2 i) := by
    unfold quantity;omega
  simpa [volume,NR53.Tape.expense] using Finset.sum_le_sum e

theorem price_parts (z : Pause F) (h : Splice.Settings F) (ℓ : ℕ)
    (y : Mem Bool) (d : Ids) :
    let m := loadPrice z h ℓ y d
    1 ≤ m ∧ access z.1.1.1.1.1 ≤ m ∧ d.1 ≤ m ∧ costList z.1.1 z.1.2.1 h ℓ y d ≤ m := by
  have l : access z.1.1.1.1.1 ≤ scaleProbe z.1.1 h ℓ := by
    unfold scaleProbe perTest lengthFee;omega
  have g := scale_pos z.1.1 h ℓ
  have b := (volume_floor z.1.2.1 h y d).trans (Nat.le_mul_of_pos_right _ g)
  dsimp only
  rw [cost_factor,loadPrice,Nat.add_mul,Nat.one_mul]
  omega

end NR53.Reserve.Bundle
