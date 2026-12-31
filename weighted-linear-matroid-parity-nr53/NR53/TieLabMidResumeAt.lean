import NR53.TieLabMidRewind

/-! A partial traversal remembers how to lift any future valid correction, including its physical form and prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {R T : ℕ}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}
variable {a k₀ : ℕ} {v v' : Grid F} {e : Segment} {y₀ y₁ : Atlas F}
  {z₀ : Cabinet F} {ξ ξ' : ℕ → Fin n → F}
  {book book' : Mem Segment}

variable {S : Outline F n}

def Resume (S : Outline F n) (color : Fin n → Bool)
    (T R : ℕ) (book : Mem Segment) (ξ : ℕ → Fin n → F)
    (g : Fin n → Fin n) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (K : Matrix (Fin n) (Fin n) F) :=
  ∀ (X : Type) (U₀ : Target F X n), color = U₀.color →
    ∀ (D : Matrix (Fin n) (Fin n) F) (y : Atlas F),
      Corrected U₀ g p h K D y → Rows ξ R D y.1 →
      ∃ D₀, Corrected U₀ S.pin S.price S.pile S.table D₀ (rewind T book R y)

theorem Resume.start (color : Fin n → Bool) (T : ℕ)
    (book : Mem Segment) (ξ : ℕ → Fin n → F) (S : Outline F n) :
    Resume S color T 0 book ξ S.pin S.price S.pile S.table :=
  fun _ _ _ _ _ c _ => ⟨_,c⟩

end NR53.Repair.Actual.Middle
