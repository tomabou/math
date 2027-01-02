import NR53.TieLabMidDescent

/-! After exactly twice the allowance in passes, all witnessed cells are small and the ascent can consume any valid correction. -/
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
variable {S : Outline F n} {f₀ : Fin n → ℕ}
open Phys.Bands Branched.Rescan
variable {δ δ' : Fin n → ℕ} {x₀ x₁ : Pencil F}

structure Terminal (z : Cabinet F) (T : ℕ) (S : Outline F n) (root : Fin n → Fin n)
    (J : Matrix (Fin n) (Fin n) F) (x : Pencil F)
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  width : x.dims = (Repair.printed z).1
  typed : Proper n x.cabinet
  trees : Roots root (currentPin n x.cabinet) (shade n z) (evalAt n x.price)
    (piles n x.cabinet) K M
  physical : Uncut.change K M = J
  start : leafPrice n x.cabinet = leafPrice n z
  cells : ∀ i a, VisibleAt z (shade n z) T a i →
    (Bands.rows (shade n z) {k | currentPin n x.cabinet k = currentPin n x.cabinet i}).card ≤ a
  resume : Resume S (shade n z) T (2*T) x.saved (Pencil.vectors n x)
    (currentPin n x.cabinet) (evalAt n x.price) (piles n x.cabinet) K

end NR53.Repair.Actual.Middle
