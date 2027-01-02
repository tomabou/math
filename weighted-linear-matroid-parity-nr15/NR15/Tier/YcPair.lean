import NR15.Tier.YbProduct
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


variable {Λ h₀ : ℤ} {μ : Fin n → Prop} {stops : Set ℕ} {u' v₂ : Route F n (Fin n)}
  {G : Matrix (Fin n) (Fin n) F} {init : Fin n → ℤ}
local notation "s₀" => Season r₀ u' v₂ r₁ color (Refill.File.count x) m (Refill.File.count y)
  π init h₀ G stops μ Λ
local notation "z₀" => Lace r₀ r₁ color (Refill.File.count x) (Refill.File.count y) stops μ Λ


open NR15.Canopy

theorem paired (s : s₀) (a : Rated x n) (b : Rated y n)
    (w : Sorted n x.tape) (p : Sorted n y.tape)
    (old_lo : ∀ k < x.count, HalfOpen r₀ k) (new_lo : ∀ l < y.count, HalfOpen r₁ l)
    (u : Internal g G) :
    Radius.CoupledSteps r₀ r₁ x.count y.count (Held r₀ r₀ stops μ Λ)
      (Held r₀ r₁ stops μ Λ) G z₀ := by
  refine ⟨s.braid w p,?_,?_,s.single,?_,?_,?_,?_⟩
  · exact fun _ h => ⟨s.right h,fun ⟨_,v⟩ => v.keep⟩
  · intro l d
    refine ⟨s.left d,?_⟩
    rintro ⟨k,t⟩
    have v := (s.old k t.old).held
    exact ⟨_,t.zone ▸ v,s.above t v⟩
  · intro i j k l r
    exact s.short _ l.old _ r.old (l.zone.trans r.zone.symm) (l.bit.trans r.bit.symm)
  · intro k l v
    have r := (matching s a b w p old_lo new_lo v).2
    exact ⟨r.head,r.col⟩
  · intro k l v i h
    exact (s.prices v h).2
  intro k l v i j h f
  have r : (r₀).owner 0 j = (r₀).owner 0 i := (u i j h).symm
  exact (s.old k v.old).closed j i (join_after s.old (Nat.zero_le _) v.old.le r) f

end NR15.Vote
