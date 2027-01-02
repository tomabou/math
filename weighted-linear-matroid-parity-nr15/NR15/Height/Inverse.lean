import NR15.Height.Remainder
import NR15.Height.Minor
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

variable {N : Matrix I I F}

/-- The old and the repaired forests can use different within-pair
coordinates. Only the regularity of whole-pair selections matters. -/
def Equivalent (α : Structure I) (Z : List I) (K N : Matrix I I F) :=
  ∀ Y, Pick α Y → (Feasible K (Y++Z) ↔ Feasible N (Y++Z))

def Unique (α : Structure I) (K : Matrix I I F) (ρ : I → ℤ) (X : List I) :=
  ∀ R, Pick α R → R ≠ [] → (∀ i ∈ R, i ∈ X) → Feasible K R → weight ρ R < 0

theorem inverse_witness (e : Built b₀ α π p s P B) (x : Pick α X)
    (a : Alt K) (f : Feasible K (X++Z)) (h : Principal (X++Z) K N)
    (q : Unique α K ρ X)
    {M : Matrix I I F} (v : Equivalent α Z M N)
    (w : ∀ Y, Pick α Y → Feasible M Y → 0 ≤ weight ρ Y) :
    Witness α M ρ X Z := by
  refine ⟨w,(v _ x).mpr (entire a f h),?_⟩
  intro Y d b
  obtain ⟨R,g,y⟩ := pick_remainder e x d.pick d.sub
  have s : R ≠ [] := by
    have k := y.length_eq
    rw [List.length_append] at k
    have := d.shorter
    intro r; simp [r] at k; omega
  have l : (X++Z).Perm ((Y++Z)++R) := by
    refine (y.append_right Z).trans ?_
    simpa only [List.append_assoc] using
      ((show (R++Z).Perm (Z++R) from List.perm_append_comm).append_left Y)
  have r := (complementary a f h l).mp ((v _ d.pick).mp b)
  have t := q _ g s (fun _ j => y.mem_iff.mpr (List.mem_append.mpr (.inr j))) r
  have c : weight ρ X = weight ρ (Y++R) := (y.map ρ).sum_eq
  rw [BlockStep.append_cost] at c
  have := d.cheap
  omega


end NR15.Height
