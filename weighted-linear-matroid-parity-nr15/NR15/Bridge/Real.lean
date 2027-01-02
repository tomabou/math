import NR15.Bridge.Word

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}

def Lifts (φ : (Fin n → F) →ₗ[F] (Fin m → F)) (e : Fin n ↪ Fin m)
    (a : Layout p T n) :=
  ∀ i, φ (axis F (a.leg i)) = axis F (e (a.leg i))

theorem Lifts.word (t : Lifts φ e a₁)
    (u : ∀ i ∈ X, i ∈ Set.range a₁.leg) :
    Wedge.push φ (term F X) = term F (X.map e) := by
  induction X with
  | nil => exact map_one _
  | cons i l h =>
    obtain ⟨j,rfl⟩ := u i List.mem_cons_self
    change Wedge.push φ (gen F (axis F (a₁.leg j)) * term F l) =
      gen F (axis F (e (a₁.leg j))) * term F (l.map e)
    rw [map_mul,push_gen,t,h (fun i g => u i (List.mem_cons_of_mem _ g))]

theorem order (g : ∀ i, e (a₁.leg i) = a₀.leg i) (h : X.Perm (a₁.order V)) :
    (X.map e).Perm (a₀.order V) := by
  have t : (a₁.order V).map e = a₀.order V := by
    unfold Layout.order
    generalize (univ : Finset (Fin p)).toList = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases b : i ∈ V <;> simp [legs,b,ih,g]
  exact (h.map e).trans (t ▸ List.Perm.refl _)


end NR15.Bridge
