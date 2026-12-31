import NR53.InitLabPeriodDirectoryProgram
import NR53.ReachTaped

/-! Expanding a support into its physical pairs preserves the exact order-sensitive exterior value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t : ℕ} {L M : Set (Fin n)} {j i : Fin n}
  {S T : Set G} {s p : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) E} {Q : G → Tagged F (Fin n) E}
  {w b u d : ℤ} {atom : E → Set (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y z t₀ : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

def chosenAxes (atom : E → Set (Fin n)) (J : Finset E) :=
  {i | ∃ k ∈ J, i ∈ atom k}

theorem chosen_single (atom : E → Set (Fin n)) (k : E) :
    chosenAxes atom {k} = atom k := by
  ext i
  simp [chosenAxes]

theorem chosen_union (atom : E → Set (Fin n)) (J K : Finset E) :
    chosenAxes atom (J ∪ K) = chosenAxes atom J ∪ chosenAxes atom K := by
  ext i
  simp only [chosenAxes,Set.mem_union,Set.mem_ofPred_eq,mem_union]
  grind

theorem chosen_nil (atom : E → Set (Fin n)) : chosenAxes atom ∅ = ∅ := by
  ext i
  simp [chosenAxes]

def Traces (L Δ : Set (Fin n)) (A₀ : Op) (x : W) :=
  Δ ⊆ L ∧ ∃ Z : List (Fin n), Z.Nodup ∧ (∀ i, i ∈ Z ↔ i ∈ Δ) ∧
    (∀ y : W, y * term F Z.reverse = term F Z.reverse * y) ∧
    x = A₀ (term F Z.reverse)

def Explains (atom : E → Set (Fin n)) (L : Set (Fin n))
    (A₀ : Op) (A : Tagged F (Fin n) E) :=
  ∀ ⦃J w b x y⦄, A J w b x y → Traces L (chosenAxes atom J) A₀ x

variable {Δ Δ' : Set (Fin n)}

theorem Traces.chose (h : Traces L Δ A₀ x) :
    Spin.Chose Δ L A₀ x := by
  obtain ⟨s,Z,n,m,_,e⟩ := h
  exact ⟨Z,n,fun i => (m _).trans ⟨fun a => ⟨s a,a⟩,And.right⟩,e⟩

theorem Explains.chose (h : Explains atom L A₀ A) (q : A J w b x y) :
    Spin.Chose (chosenAxes atom J) L A₀ x := (h q).chose

end NR53.Branched.Rescan.Period
