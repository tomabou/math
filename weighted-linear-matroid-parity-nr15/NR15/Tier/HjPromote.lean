import NR15.Tier.HhFactor
import NR15.Tier.HcSync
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


variable {M₀ N₀ G₀ C₀ X₀ Y₀ : Matrix (Fin m) (Fin m) F}

theorem invertible (u : IsUnit X) : IsUnit (inflate e X) :=
  (inflate_block _ _).invertible ((inflate_slice e X).symm ▸ u)

theorem Product.promote (s : Product G₀ X Y M₀ N₀ X₀ Y₀ C₀)
    (v : ∀ i ∈ Set.range e, G i = inflate e G₀ i)
    (q : ∀ i j, G i j ≠ 0 → j ∈ Set.range e → i ∈ Set.range e) :
    Product G (inflate e X) (inflate e Y) (inflate e M₀) (inflate e N₀)
      (inflate e X₀) (inflate e Y₀) (inflate e C₀) := by
  refine ⟨?_,?_,?_,invertible s.unit,invertible s.oldV,invertible s.newV,invertible s.oldW,
    invertible s.newW⟩
  · rw [s.before,inflate_mul,inflate_mul]
  · rw [s.after,inflate_mul,inflate_mul]
  apply commute_extra (inflate_block _ _) (block_lift v (inflate_block _ _) q)
  change inflate e C₀ * inflate e G₀ = inflate e G₀ * inflate e C₀
  rw [← inflate_mul,← inflate_mul,s.common.eq]

structure Localized (U : Set (Fin n)) (C M N P Q : Matrix (Fin n) (Fin n) F) : Prop where
  common : Forest.Block U C
  oldV : Forest.Block U M
  newV : Forest.Block U N
  oldW : Forest.Block U P
  newW : Forest.Block U Q

theorem Localized.extended : Localized (Set.range e) (inflate e C₀) (inflate e M₀)
    (inflate e N₀) (inflate e X₀) (inflate e Y₀) :=
  ⟨inflate_block _ _,inflate_block _ _,inflate_block _ _,inflate_block _ _,inflate_block _ _⟩

theorem Localized.plain (h : Forest.Block U A) :
    Localized U A 1 1 1 1 :=
  ⟨h,trivial_block,trivial_block,trivial_block,trivial_block⟩

end NR15.Reel
