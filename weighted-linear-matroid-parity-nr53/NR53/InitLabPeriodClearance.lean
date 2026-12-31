import NR53.InitLabPeriodStationed
import NR53.InitLabPeriodCreatedAll

/-! At entry, erasing the selected pivot leaves enough slack for either side after a tie. -/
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

theorem Verified.clearance (q₁ : Verified x C root s)
    (r : r₀ = x.1.1.1.1.1.2) (size : r₀ ≤ n)
    (D H d m : ℕ) (b : Addr) (l : IndexStack F) :
    let v := tables n r₀ D H x
    let y := trimmed n v x
    Clearance (Stock.create n m d x v b l) (Stock.columns n y) (4*H+2) y := by
  dsimp only [Clearance]
  rw [Stock.create_levels]
  apply (q₁.sheltered r₀ D H).map (q₁.trimmed_order size D H)
  rintro j L v ⟨t,rfl,e⟩ named wide
  have edge : Cut x D t j :=
    ⟨v,lt_of_not_ge (fun w => wide (flat_two q₁ v (not_lt.mpr w))),e j v⟩
  rw [Stock.create_virtual] at named
  have light : branchRows r₀ x t j < 4*H := lt_of_not_ge fun p =>
    named ((in_virtual q₁ size).mpr ⟨j,t,⟨edge,p⟩,v⟩)
  have count := rows_of_count (cell x t j) r
  refine Nat.add_le_add_right ?_ _
  apply le_trans (Finset.card_le_card (Finset.erase_subset _ _))
  change (Bands.rows (Stock.columns n x) (cell x t j)).card ≤ 4 * H
  rw [count]
  exact light.le

theorem Positioned.stationed (v : Positioned c b α D d H t N ρ old x)
    (q : Clearance c (Stock.columns n x) H x) :
    Stationed c b α D d H t N ρ old x :=
  ⟨v.labels,v.partition,v.clock,arranged_of_ordered v.order _,v.sums,v.ids,v.prior,q⟩

end NR53.Branched.Rescan.Period
