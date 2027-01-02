import NR15.Tier.WxMain
import NR15.Tier.WvLaw
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable {Y Y' : Type} {u : Route F n Y} {v : Route F n Y'} {f : Fin n → F}
  {color : Fin n → Bool} {P : Fin n → ℤ} {c : ℤ}
set_option maxHeartbeats 1200000
variable [NeZero n]
  {H H' : Form F (Fin n → F)} {g g' : Fin n → Fin n}
local notation "r₀" => Old.route g x H
local notation "r₁" => Old.route g' y H'
local notation "id₀" => Function.Embedding.refl (Fin n)
open NR15.Radius
variable {R : ℕ → ℕ → Prop}
local notation "L₁" => Old.area n (Refill.File.tape y)

theorem Agreement.exact (v : Agreement x y id₀ R) (a : Rated x n) (b : Rated y n)
    (old : RunsTo r₀ color x.count) (fresh : RunsTo r₁ color y.count)
    (old_lo : ∀ k < x.count, HalfOpen r₀ k)
    (new_lo : ∀ l < y.count, HalfOpen r₁ l)
    (w : ∀ ⦃k l⦄, R k l → Evidence r₀ r₁ color k l)
    (k l) (p : R k l) :
    States x y id₀ (L₁ l) k l ∧ SameStep x y id₀ k l := by
  refine v.all ?_ k l p
  intro k l p u
  obtain ⟨q,t⟩ := v.pairs.valid p
  have z : (r₀).zone k = (r₁).zone l := by
    ext i
    exact v.pairs.mem (g:=i) p
  have h : (r₀).dur k = (r₁).dur l := congrArg Int.toNat (v.length p)
  have e : Alike r₀ r₁ k l :=
    ⟨z,h,fun i r => u.price i ((v.pairs.mem (g:=i) p).mp r)⟩
  obtain ⟨f,d,s⟩ := (w p).force old fresh q t rfl rfl h
    (fun w i h => u.rows w _ ((v.pairs.mem (g:=i) p).mp h))
  obtain ⟨r,j⟩ := decided a b q t (old _ q) (fresh _ t) e
    (old_lo _ q) (new_lo _ t) d s u.toSync z.subset
  exact ⟨r,fun i => congrFun j i⟩

end NR15.Vote
