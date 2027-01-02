import NR15.Tier.WgChild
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


theorem same_basis (a : Footprint r κ β root π p σ J C W) :
    W = Old.basis n κ κ.1 ∧ Function.Surjective W := by
  obtain ⟨_,A₀,_,h,m,_⟩ := a.saved
  rw [← m]
  exact ⟨(final_basis h.taped a.size).symm,
    (mat_bij h.clean.built.operator (vac_ne h.clean.built.confined.one)).2⟩

theorem same_matrix {root' : Fin n → Fin n} {r' : Bool}
    {J' C' : Matrix (Fin n) (Fin n) F}
    (a : Footprint r κ β root π p σ J C W)
    (t : Footprint r' κ γ root' π' p' σ' J' C' N)
    (x : Pulls G W M) (z : Pulls D N M) : G = D := by
  have v := same_basis a
  have y : N = W := (same_basis t).1.trans v.1.symm
  subst N
  ext i j
  obtain ⟨k,h⟩ := v.2 (axis F i)
  have q := congrFun ((x k).trans (z k).symm) j
  rw [h,Matrix.mulVec,dot_axis,Matrix.mulVec,dot_axis] at q
  exact q

end NR15.Radius
