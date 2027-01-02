import NR15.Tier.SwActive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
local notation "r₀" => Old.replay τ y H₀
local notation "u₀" => Route.columns r₀ o b
local notation "k₀" => onChildren (Route.owner r₀ (o+b)) (Route.contact r₀ o)

local notation "d₀" => Route.delay r₀ o b
local notation "J₀" => Uncut.change (adjusted s d₀ k₀ u₀) (Route.basis r₀ o)
open Skew.Hubs Phys.Reader.Collect Roll
variable {U H : Type} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

variable {t t' u₁ : ℤ} {Q : Fin n → ℤ}
local notation "q₀" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst z))))

def Rebound (P Q d : Fin n → ℤ) (t l : ℤ) (G : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, G⁻¹ j i ≠ 0 → Q i ≤ P j + l + (if t ≤ d j then 0 else t)

theorem reb_start (h : Window P Q G l) : Rebound P Q d 0 l G := by
  intro i j t
  simpa using h.back j i t

theorem late_inv (h : Late d t G) : Late d t G⁻¹ := by
  have g : Internal (fun i => max t (d i)) G := by
    intro i j m
    dsimp only
    by_cases e : t < d i ∨ t < d j
    · rw [h i j m e]
    omega
  intro i j z r
  have := internal_inverse g _ _ z
  omega

theorem reb_slide (h : Rebound P Q d t l G) (p : 0 ≤ t)
    (m : Late d t G)
    (k : Late d t D)
    (a : Carries Q Q D)
    (u : t ≤ t')
    (z : ∀ i, p' i ≤ Q i + (if t < d i then 0 else t'-t)) :
    Rebound P p' d t' l (D*G) := by
  intro i j v
  rw [Matrix.mul_inv_rev] at v
  obtain ⟨b,e,y⟩ := mul_trace v
  have f := h b j e
  have q := a.inverse rfl b i y
  have x := z i
  by_cases r : t < d j
  · have s := late_inv m j b e (.inl r)
    have y := late_inv k b i y (.inl (by omega))
    split_ifs at * <;> omega
  split_ifs at * <;> omega

theorem reb_peel (h : Rebound P Q d t l G) (a : Carries Q Q D) :
    Rebound P Q d t l (D*G) := by
  intro i j v
  rw [Matrix.mul_inv_rev] at v
  obtain ⟨b,e,y⟩ := mul_trace v
  exact (a.inverse rfl b i y).trans (h b j e)

end NR15.Radius
