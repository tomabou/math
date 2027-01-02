import NR15.Tier.HaInflate
import NR15.Tier.YdCut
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


def step (n : ℕ) [NeZero n] (κ : Replace.Packet F) (o : ℕ) :=
  changeAt (Old.pin n κ o) (Old.delta n κ o)

def flagged (κ : Replace.Packet F) (μ : Fin n → Prop) (o : ℕ) :=
  ∃ i ∈ Old.area n κ o, μ i

def full (n : ℕ) [NeZero n] (κ : Replace.Packet F) (b l : ℕ) :=
  chain (fun k => step n κ (b+k)) (fun _ => True) l

def marked (κ : Replace.Packet F) (μ : Fin n → Prop) (b l : ℕ) :=
  chain (fun k => step n κ (b+k)) (fun k => flagged κ μ (b+k)) l

theorem concat {T : Type} [Monoid T] (f : ℕ → T) (c : ℕ → Prop) (b l : ℕ) :
    chain (fun k => f (0+k)) (fun k => c (0+k)) (b+l) =
      chain (fun k => f (0+k)) (fun k => c (0+k)) b *
        chain (fun k => f (b+k)) (fun k => c (b+k)) l := by
  simp only [Nat.zero_add]
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,Filtered.chain,ih,Filtered.chain,mul_assoc]

theorem full_add (n : ℕ) [NeZero n] (κ : Replace.Packet F) (b l : ℕ) :
    full n κ 0 (b+l) = full n κ 0 b * full n κ b l :=
  concat (step n κ) (fun _ => True) b l

theorem marked_add (κ : Replace.Packet F) (μ : Fin n → Prop) (b l : ℕ) :
    marked κ μ 0 (b+l) = marked κ μ 0 b * marked κ μ b l :=
  concat (step n κ) (flagged κ μ) b l

theorem basis (n : ℕ) [NeZero n] (κ : Replace.Packet F) (l : ℕ) :
    Old.basis n κ l = Matrix.toLin' (full n κ 0 l)ᵀ := by
  induction l with
  | zero =>
    ext i j
    simp [Old.basis,full,scan]
  | succ l ih =>
    change (Old.advance n κ l).comp (Old.basis n κ l) = _
    rw [ih]
    unfold full
    rw [taken (A:=fun _ => True) trivial,Nat.zero_add]
    ext1 v
    simp [Old.advance,Matrix.mulVec_mulVec,Matrix.transpose_mul,step]

end NR15.Reel
