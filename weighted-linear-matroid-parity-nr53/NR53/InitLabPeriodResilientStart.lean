import NR53.InitLabPeriodResilient
import NR53.InitLabPeriodClearance
import NR53.InitLabPeriodStationStep

/-! Each initially short subtree admits the full cover. Saved cell equality then transports this certificate across any allowed numerical move. -/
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
open Phys.Bands
variable {h₀ : ℕ} {len : Mem ℕ}
namespace Bound

theorem Resilient.move [Fintype G] (r : Resilient n c H (start z₀ 0))
    (q : Stationed c b α D d H t N ρ old (start z₀ 0))
    (w : Stacked R (start z₀ 0) pieces)
    (a : Stacked R (start z₀ stepCount) pieces)
    (pos : 0 < D) (v : t + 2*stepCount < D+2) :
    Resilient n c H (start (moved z₀ stepCount) 0) := by
  have f₁ := (q.clock.move pos w v).2
  have eq : Stock.columns n (start (moved z₀ stepCount) 0) =
      Stock.columns n (start z₀ 0) := (walk_sides (Front.walk a)).1
  intro i
  rw [eq]
  exact Fenced_enough (Sheltered.move r q.clock pos w v i) (fun j _ _ k l => f₁ _ _ l)

end Bound

open _root_.NR53.Branched.Rescan.Period.Bound

theorem Verified.resilient (q₁ : Verified x C root s)
    (r : r₀ = x.1.1.1.1.1.2) (size : r₀ ≤ n)
    (D H d m : ℕ) (b : Addr) (l : IndexStack F) :
    let v := tables n r₀ D H x
    let y := trimmed n v x
    Resilient n (Stock.create n m d x v b l) (4*H+2) y := by
  intro v y
  unfold Resilient
  rw [Stock.create_levels]
  apply (q₁.sheltered r₀ D H).map (q₁.trimmed_order size D H)
  rintro j L h ⟨t,rfl,e⟩ real
  let c := Stock.create n m d x v b l
  refine ⟨fun i => ((y.2 i.val).1,c.mark i.val,(y.2 i.val).2.2),
    fun _ _ => ⟨rfl,fun _ _ => rfl⟩,.small ?_⟩
  by_cases wide : TwoAxes (cell x t j)
  · exact .inl wide
  have edge : Cut x D t j :=
    ⟨h,lt_of_not_ge (fun w => wide (flat_two q₁ h (not_lt.mpr w))),e j h⟩
  have named := real j h
  rw [Stock.create_virtual] at named
  have light : branchRows r₀ x t j < 4*H := lt_of_not_ge fun p =>
    named ((in_virtual q₁ size).mpr ⟨j,t,⟨edge,p⟩,h⟩)
  right
  change (Bands.rows (Stock.columns n x) (cell x t j)).card + 3 ≤ 4*H+2
  rw [rows_of_count (cell x t j) r]
  change branchRows r₀ x t j + 3 ≤ 4*H+2
  omega

end NR53.Branched.Rescan.Period
