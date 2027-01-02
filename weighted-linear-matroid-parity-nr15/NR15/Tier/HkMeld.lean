import NR15.Tier.HjPromote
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
variable {A' B' C' M' N' P' Q' : Matrix (Fin n) (Fin n) F}


theorem Localized.mul (h : Localized U C M N P₀ Q₀) (g : Localized V C' M' N' P' Q')
    (d : Disjoint U V) :
    Localized (U ∪ V) (C*C') (M*M') (N*N') (P₀*P') (Q₀*Q') :=
  ⟨h.common.mul g.common d,h.oldV.mul g.oldV d,h.newV.mul g.newV d,
    h.oldW.mul g.oldW d,h.newW.mul g.newW d⟩

theorem gather (u : Forest.Block U M) (v : Forest.Block U P₀)
    (a : Forest.Block V C') (b : Forest.Block V M') (d : Disjoint U V) :
    C * (M * P₀) * (C' * (M' * P')) = C * C' * (M * M' * (P₀ * P')) := by
  rw [← mul_assoc _ C',mul_assoc C _ C',(u.same v).comm a d,← mul_assoc C C',
    mul_assoc (C*C'),← mul_assoc _ M',mul_assoc M P₀,v.comm b d ]
  simp only [mul_assoc]

theorem Product.mul (h : Product G A B M N P₀ Q₀ C) (g : Product G A' B' M' N' P' Q' C')
    (a : Localized U C M N P₀ Q₀) (b : Localized V C' M' N' P' Q') (d : Disjoint U V) :
    Product G (A*A') (B*B') (M*M') (N*N') (P₀*P') (Q₀*Q') (C*C') := by
  refine ⟨?_,?_,h.common.mul_left g.common,h.unit.mul g.unit,h.oldV.mul g.oldV,
    h.newV.mul g.newV,h.oldW.mul g.oldW,h.newW.mul g.newW⟩
  · rw [h.before,g.before,gather a.oldV a.oldW b.common b.oldV d]
  rw [h.after,g.after,gather a.newV a.newW b.common b.newV d]

end NR15.Reel
