import NR15.Tier.HdInterval
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log NR15.Radius
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {κ κ' : Replace.Packet F} {κ₀ : Replace.Packet F} {μ : Fin n → Prop} {ν : Fin m → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {u₀ v₀ : Route F n (Fin n)} {σ₀ : Fin n → Bool} {stops : Set ℕ}
    {δ : ℤ} {G C M N D P₀ Q₀ : Matrix (Fin n) (Fin n) F}


structure Product (G A B M N P Q C : Matrix (Fin n) (Fin n) F) : Prop where
  before : A = C * (M * P)
  after : B = C * (N * Q)
  common : Commute C G
  unit : IsUnit C
  oldV : IsUnit M
  newV : IsUnit N
  oldW : IsUnit P
  newW : IsUnit Q

theorem combine (q : Cutoff u₀ v₀ σ₀ k l G stops μ δ) :
    ∃ C, Product G (chain (shearAt u₀) (fun _ => True) k)
      (chain (shearAt v₀) (fun _ => True) l)
      (looseMatrix u₀ u₀ k stops μ δ) (looseMatrix u₀ v₀ l stops μ δ)
      (chargedMatrix u₀ k μ) (chargedMatrix v₀ l μ) C := by
  refine ⟨chain (shearAt u₀) (Held u₀ u₀ stops μ δ) k,?_,?_,
    (q.paired.fixed_chain q.old).symm,product_unit q.old,product_unit q.old,product_unit q.new,
    product_unit q.old,product_unit q.new⟩
  · rw [q.paired.old_split q.old,partition_marks q.old u₀ (fun _ _ h => q.old_clean h)]
  rw [q.paired.new_split q.new,partition_marks q.new u₀ (fun _ h g => q.new_clean h g),
    ← q.paired.common q.new]

theorem Product.act (s : Product G A B M N P₀ Q₀ C)
    (z : B * D = G * A) :
    D = (N * Q₀)⁻¹ * G * (M * P₀) := by
  rw [s.before,s.after,mul_assoc,← mul_assoc G,s.common.symm.eq,mul_assoc C G] at z
  have h := s.unit.mul_left_cancel z
  rw [mul_assoc,← h,← mul_assoc,Matrix.nonsing_inv_mul,Matrix.one_mul]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (s.newV.mul s.newW)

theorem Product.plain (h : Commute A G) (u : IsUnit A) :
    Product G A A 1 1 1 1 A := by
  exact ⟨by simp,by simp,h,u,isUnit_one,isUnit_one,isUnit_one,isUnit_one⟩

end NR15.Reel
