import NR15.Tier.SwFirst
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

variable {V : Type} [Fintype V] {f : V → Fin n → F} {times : V → ℤ}

def extra (s : Fin n) (d : Fin n → ℤ) (K : Matrix (Fin n) (Fin n) F) :=
  matrixForm (biv_alt (lateRow s d K) (axis F s))

theorem extra_mat (s : Fin n) (d : Fin n → ℤ) (K : Matrix (Fin n) (Fin n) F) :
    physical (extra s d K) = biv (lateRow s d K) (axis F s) := by
  ext i j;exact matrix_at (biv_alt (lateRow s d K) (axis F s)) i j

theorem extra_legal (h : Joined s P d times (rowBits n a) f K) (l : ℤ) :
    Wedge.Legal (outerPrices s P d l) (tones n a) (extra s d K) := by
  have e (i) (t : lateRow s d K i ≠ 0) :
      0 ≤ outerPrices s P d l i + outerPrices s P d l s ∧ tones n a i + tones n a s = 0 := by
    obtain ⟨k,g⟩ := h.beta t
    have y : i ≠ s := fun m => k (by rw [m])
    constructor
    · rw [outerPrices,outerPrices,ite_eq_right y,ite_eq_left rfl]
      omega
    cases u : rowBits n a i <;> cases v : rowBits n a s <;>
      simp [tones,Branched.signs,u,v] at k ⊢
  intro i j t
  change physical (extra s d K) i j ≠ 0 at t
  rw [extra_mat,biv,Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.vecMulVec_apply] at t
  by_cases u : j = s
  · subst j
    apply e
    intro w
    have r : lateRow s d K s = 0 := by simp [lateRow,h.first]
    simp [r,w] at t
  by_cases v : i = s
  · subst i
    rw [add_comm,add_comm (tones _ _ _)]
    apply e
    intro w
    simp [axis,u,w] at t
  simp [axis,u,v] at t

theorem extra_correct (h : Joined s P d times color f K) :
    adjusted s d K f = K + transport (changeAt s (summed f)) (physical (extra s d K)) := by
  have u : changeAt s (summed f) *ᵥ lateRow s d K = lateRow s d K := by
    funext i; rw [change_vector,show lateRow s d K s = 0 by simp [lateRow,h.first],mul_zero,add_zero]
  have w : changeAt s (summed f) *ᵥ axis F s = center s f := by
    funext i; rw [change_vector];simp [axis,center]
  rw [extra_mat,transport_biv,u,w,adjusted,biv,biv,sub_eq_add_neg,neg_sub]

theorem extra_change (h : Joined s P d times color f K) (W : (Fin n → F) →ₗ[F] (Fin n → F)) :
    Uncut.change (adjusted s d K f) W =
    Uncut.change K W + Uncut.change (physical (extra s d K)) (chainMap s f W) := by
  have c : Pulls (changeAt s (summed f)) W (chainMap s f W) := fun _ => rfl
  rw [extra_correct h,← c.change]
  ext i j
  simp [Uncut.change,Matrix.add_mulVec,dotProduct_add]

end NR15.Radius
