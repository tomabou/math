import NR53.InitLabPeriodPositioned
import NR53.RapidWalk
import NR53.BranchedMove

/-! Removing the source can only touch unmarked axes, so the same period state is valid after each numerical step. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}
variable {old : Cabinet F} {z₀ : Depot F} {stepCount : ℕ}

theorem walk_sides (h : Front.Walk R x pieces y) :
    Stock.columns n y = Stock.columns n x ∧
      Front.paint n y.1.1 = Front.paint n x.1.1 := by
  induction h with
  | stop => exact ⟨rfl,rfl⟩
  | step _ _ ih => exact ih

/-! The numerical unit uses at most three inspections. The same stack traversal produces both the depot and the terminal graph. -/

def movePrice (n r : ℕ) : ℝ := 3*((n:ℝ)+1)*((r:ℝ)+2)

theorem one_price (z₀ : Depot F) :
    Front.stackTime (start z₀ 1) ≤ movePrice z₀.1.1.1.1.1 z₀.1.1.1.1.2 := by
  have c : checks (start z₀ 1) ≤ 3 := by
    dsimp only [checks]
    have : leftTime (start z₀ 1) = 2 := rfl
    omega
  calc
    _ ≤ 3 * visitTime (start z₀ 1).1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast c)
        (zero_le_one.trans (visit_bound _).1)
    _ = _ := by
      simp only [visitTime,aspect,start,Ordinary.preset,movePrice]
      push_cast
      ring

end NR53.Branched.Rescan.Period
