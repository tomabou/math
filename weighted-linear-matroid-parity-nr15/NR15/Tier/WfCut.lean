import NR15.Tier.WfShared
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}




variable {κ' : Replace.Packet F} {r' : Bool} [NeZero n]
  (b : Binary root)
  (a : Taped (orderTag n κ).Known r 0 α π p σ T A₀)
  (v : Taped (orderTag n κ').Known r' 0 β π' p' σ' T' B₀)
  (e : respects root α) (f : respects root β)
  (o₀ : α.zone = Set.univ) (o₁ : β.zone = Set.univ)
  (c₀ : Wedge.Legal p σ H₀) (c₁ : Wedge.Legal p' σ' F₀)
  (k : forestForm H₀ A₀ = forestForm F₀ B₀)
  (h : IsUnit G) (w : Pulls G (mat B₀) (mat A₀))
  (a₀ : Closed L α) (a₁ : Closed L β)
  (d₀ : Here L p p' G 0) (d₁ : Here L p' p G⁻¹ 0)
  (y₀ : i ∈ L) (q : root i ≠ root j)

include a v b e f o₀ o₁ c₀ c₁ k h w a₀ a₁ d₀ d₁ y₀ q
theorem local_pair_le :
    shared κ i j 0 α.nodes ≤ shared κ' i j 0 β.nodes := by
  obtain ⟨Z,_,s,r,t,y⟩ := shared_cut b v f (show i ∈ β.zone by rw [o₁];exact Set.mem_univ _) q
  have g : Complete root (Z ∩ L) := by
    intro i j m
    have z := closed_pair b a.built e (show i ∈ α.zone by rw [o₀];exact Set.mem_univ _) m
    have z' := closed_pair b a.built e (show j ∈ α.zone by rw [o₀];exact Set.mem_univ _) m.symm
    exact and_congr (t _ _ m) ⟨a₀ _ _ z,a₀ _ _ z'⟩
  have s₀ : i ∈ Z ∩ L := ⟨s,y₀⟩
  have r₀ : j ∉ Z ∩ L := fun t => r t.1
  have u := shared_lower a s₀ r₀
  have r₁ := clip_radius v a₁ (old_paired f t)
  have m := local_limit a.built (old_paired e g) o₀ c₀ v.built (old_paired f g)
    o₁ c₁ k h w (le_refl 0) a₀ a₁ Set.inter_subset_right d₀ d₁
  omega

theorem local_pair_eq :
    shared κ i j 0 α.nodes = shared κ' i j 0 β.nodes := by
  have u : G * G⁻¹ = 1 := mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have z : Pulls G⁻¹ (mat A₀) (mat B₀) := by
    intro x
    rw [← w x,mulVec_mulVec,← transpose_mul,u,transpose_one,one_mulVec]
  exact le_antisymm (local_pair_le b a v e f o₀ o₁ c₀ c₁ k h w a₀ a₁ d₀ d₁ y₀ q)
    (local_pair_le b v a f e o₁ o₀ c₁ c₀ k.symm (isUnit_nonsing_inv_iff.mpr h) z a₁ a₀ d₁
      (by rw [Matrix.inv_eq_left_inv u];exact d₀) y₀ q)

end NR15.Radius
