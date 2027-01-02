import NR15.Tier.WaMark
import NR15.Tier.WaDistance
/-! Sharp comparison of two common path lengths, in the numerical
postorder representation used for both small and large repricings. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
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



variable {κ' : Replace.Packet F} {r' : Bool}
  (b : Binary root)
  (a : Footprint r κ α root π p σ J C W)
  (v : Footprint r' κ' β root π' p' σ' J D M)
  (g : Window p p' G l) (w : Pulls G M W) (z : 0 ≤ l)
  (q : root i ≠ root j)

variable [NeZero n]
include a v b g w z q

theorem shared_le :
    shared κ i j 0 κ.1 ≤ shared κ' i j 0 κ'.1 + l := by
  obtain ⟨T,A₀,H₀,f,m,c,_,_,e⟩ := a.saved
  obtain ⟨T',B₀,F₀,h,u,d,_,_,k⟩ := v.saved
  obtain ⟨Z,_,s,r,t,y⟩ := shared_cut b h.taped v.pairs (show i ∈ β.zone by rw [v.full];exact Set.mem_univ _) q
  have e₁ : forestForm H₀ A₀ = forestForm F₀ B₀ :=
    Contacts.physical_unique (e.trans k.symm)
  have e₂ : Pulls G (mat B₀) (mat A₀) := by rw [u,m];exact w
  have e₃ := shared_lower f.taped s r
  have e₄ := shared_lower h.taped s r
  have e₅ := shared_nonneg κ' i j 0 β.nodes
  have e₆ := radius_bound f.clean.built (old_paired a.pairs t) a.full c h.clean.built
    (old_paired v.pairs t) v.full d e₁ g e₂ (by omega)
  rw [a.size,v.size]
  omega

theorem shared_bound :
    |shared κ i j 0 κ.1 - shared κ' i j 0 κ'.1| ≤ l := by
  have t : Window p' p G⁻¹ l :=
    ⟨isUnit_nonsing_inv_iff.mpr g.unit,g.back,by rw [Matrix.inv_eq_left_inv g.forward];exact g.front⟩
  have u : Pulls G⁻¹ W M := by
    intro x
    rw [← w x,mulVec_mulVec,← transpose_mul,g.forward,transpose_one,one_mulVec]
  have r := shared_le b a v g w z q
  have s := shared_le b v a t u z q
  rw [abs_le]
  omega

end NR15.Radius
