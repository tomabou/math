import NR53.GrebeReportRelate
import NR53.WideLabVacuum

/-! Compare raw support costs before taking spans at the root. This allows the physically stored orders of the children to differ. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {X Y : List (Fin n)} {V : Selection p}

open Spin Spin.Deferred
variable {Z₀ : List (Fin n)} {s₀ σ π₀ p₀ : Fin n → ℤ}
  {γ ξ : ℤ} {Ω : Set (Fin n)}
  {E₀ B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u : Ext F (Fin n → F)}

open NR53.Branched.Rescan.Period Recovery.Extract
variable {U G₀ : Type} [Fintype U] {W : Family F (Fin n) U}
  {R : Hubs W G₀} {c : Cabinet F} {P : G₀ → FamilyOut F (Fin n)}
  {S₀ : Set G₀} {Z : Finset (Fin n)} {g₀ : Fin n → Prop}

theorem exact_cost_root (leg : Legal p₀ s H) (valid : ValidAt Ω Q₀ p₀ s)
    (par : Parallel Q₀ (Join P S₀)) :
    (∃ y ∈ tightSet Q₀, testAxes (exactForm p₀ H) Z y ≠ 0) ↔
      payable P S₀ H Z (-(∑ i ∈ Z, p₀ i)) := by
  have eq {w d : ℤ} {x y : Ext F (Fin n → F)} (m : Q₀ w d x y) :
      testAxes (exactForm p₀ H) Z y ≠ 0 ↔
        w = -(∑ i ∈ Z, p₀ i) ∧ vac (H.C (fixedAxes F Z * x)) ≠ 0 := by
    have h := (((fixed_grade p₀ s Z).product (valid.sound.bound m).1).contract
      leg.zero_slack).scalar.2
    change vac ((exactForm p₀ H).C (fixedAxes F Z * y)) ≠ 0 ↔ _
    unfold exactForm
    rw [h]
    by_cases e : w = -(∑ i ∈ Z, p₀ i)
    · rw [ite_eq_left (by omega),and_iff_right e]
    · rw [ite_eq_right (by omega)]
      simp [e]
  constructor
  · rintro ⟨y,⟨w,d,x,m⟩,u⟩
    obtain ⟨h,k⟩ := (eq m).mp u
    subst w
    exact ⟨x,(par _ _).mp ⟨d,y,m⟩,k⟩
  · rintro ⟨x,a,u⟩
    obtain ⟨d,y,m⟩ := (par _ _).mpr a
    exact ⟨y,⟨_,_,_,m⟩,(eq m).mpr ⟨rfl,u⟩⟩

end NR53.Branched.Restart
