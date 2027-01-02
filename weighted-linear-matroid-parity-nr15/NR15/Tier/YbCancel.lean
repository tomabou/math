import NR15.Tier.YbProduct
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


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}

open NR15.Coat

open NR53.Branched.Reduce.Peel Wedge.Spin.Fold
variable {w' : Route F n (Fin n)}

variable {v₂ w₂ : Route F n (Fin n)} {ℓ l₂ m₂ : ℕ}

variable {stops : Set ℕ} {δ : ℤ}

variable {r₀ : Route F n (Fin n)}
local notation "S₀" => Season r₀ u' v₂ w₂ color m m' l' π init h G stops μ δ

open NR15.Filtered
variable {A B : ℕ → Prop} {a₁ b₁ : ℕ} {R : ℕ → ℕ → Prop}


theorem action_eq (p : RunsTo u color m) (q : RunsTo u' color m')
    (a : u.basis 0 = LinearMap.id) (b : u'.basis 0 = LinearMap.id)
    (w : Pulls D (u'.basis m') (Gauge.relabel (u.basis m) G)) :
    chain (shearAt u') (fun _ => True) m' * D =
      G * chain (shearAt u) (fun _ => True) m := by
  rw [product_basis p a,product_basis q b] at w
  ext i j
  have r := w (Pi.single i 1)
  simp only [Gauge.relabel,LinearMap.comp_apply,Matrix.toLin'_apply,
    Matrix.mulVec_single_one,Matrix.col] at r
  simpa [Matrix.mul_apply,mul_comm,Matrix.mulVec,dotProduct] using congrFun r j

def remain (u : Route F n Y) (m : ℕ) (A : ℕ → Prop) :=
  chain (shearAt u) (fun k => ¬A k) m

theorem CoupledSteps.cancel (f : CoupledSteps u u' m m' A B G R)
    (p : RunsTo u color m) (q : RunsTo u' color m')
    (a : u.basis 0 = LinearMap.id) (b : u'.basis 0 = LinearMap.id)
    (w : Pulls D (u'.basis m') (Gauge.relabel (u.basis m) G)) :
    remain u' m' B * D = G * remain u m A := by
  have r := action_eq p q a b w
  rw [f.old_split p,f.new_split q,← f.common q,mul_assoc,← mul_assoc G,(f.fixed_chain p).eq,
    mul_assoc] at r
  exact (product_unit (A:=A) p).mul_left_cancel r

theorem CoupledSteps.act (f : CoupledSteps u u' m m' A B G R)
    (p : RunsTo u color m) (q : RunsTo u' color m')
    (a : u.basis 0 = LinearMap.id) (b : u'.basis 0 = LinearMap.id)
    (w : Pulls D (u'.basis m') (Gauge.relabel (u.basis m) G)) :
    D = (remain u' m' B)⁻¹ * G * remain u m A := by
  rw [mul_assoc,← f.cancel p q a b w,← mul_assoc,Matrix.nonsing_inv_mul,
    Matrix.one_mul]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (product_unit q)

end NR15.Radius
