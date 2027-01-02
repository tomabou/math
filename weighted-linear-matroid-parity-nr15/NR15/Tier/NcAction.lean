import NR15.Tier.NbSwap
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

variable {G D : Matrix (Fin n) (Fin n) F} {s : Log.Ledger F}

theorem Grouped.replaced (q : Alike κ κ' μ) (h : Orderly n κ) (p : Orderly n κ')
    (v : Grouped U d G (full n κ' 0 κ'.1) B (marked κ' μ 0 κ'.1) A s)
    (e : B * D = G * full n κ 0 κ.1) :
    ∃ M N, Traces d M s.1 ∧ Traces d N s.2 ∧ IsUnit M ∧ IsUnit N ∧
      IsUnit (marked κ μ 0 κ.1) ∧ IsUnit A ∧ D = (N*A)⁻¹ * G * (M*marked κ μ 0 κ.1) := by
  obtain ⟨C,M,N,y,z,_,u⟩ := v
  have f : full n κ 0 κ.1 = C * (M * marked κ μ 0 κ.1) := by
    have k := u.before
    rw [p.factor μ,← Matrix.mul_assoc] at k
    have r := u.oldW.mul_right_cancel k
    have w := q.untouched (k:=κ.1) le_rfl
    rw [h.factor μ,w,show uncharged κ' μ κ.1 = uncharged κ' μ κ'.1 from
      congrArg _ q.size,r,Matrix.mul_assoc]
  have a := h.markedUnit μ
  have l : Product G (full n κ 0 κ.1) B M N (marked κ μ 0 κ.1) A C :=
    ⟨f,u.after,u.common,u.unit,u.oldV,u.newV,a,u.newW⟩
  exact ⟨M,N,y,z,u.oldV,u.newV,a,u.newW,l.act e⟩

end NR15.Reel
