import NR15.Tier.WsForce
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

theorem forced (a : Rated x n) (b : Rated y n) (d : k < x.count) (d' : l < y.count)
    (u : Row r₀ color k) (v : Row r₁ color l) (w : Alike r₀ r₁ k l)
    (z : Beam r₀ k f)
    (h : Raised r₁ l f ((r₀).price k ((r₀).top k) + ((r₁).dur l:ℤ)))
    (s : Sync x y id₀ L k l) (m : (r₀).zone k ⊆ L) :
    (r₀).top k = (r₁).top l := by
  by_contra p
  obtain ⟨t,r,j,q⟩ := contend u v w z h p
  have c := u.held
  have e := v.held
  rw [← w.zone] at e
  have a₀ : High x k ((r₁).top l) ((r₀).top k) :=
    a.prefers d rfl e t.symm j (Ne.symm p)
  have b₀ : High y l ((r₀).top k) ((r₁).top l) :=
    b.prefers d' rfl (show (r₀).top k ∈ (r₁).zone l from w.zone ▸ c) r q p
  have u₁ : High x k ((r₀).top k) ((r₁).top l) := (s.high (m c) (m e)).mpr b₀
  exact p (u₁.antisymm a d.le a₀)

theorem decided (a : Rated x n) (b : Rated y n) (d : k < x.count) (d' : l < y.count)
    (u : Row r₀ color k) (v : Row r₁ color l) (w : Alike r₀ r₁ k l)
    (e : HalfOpen r₀ k) (e' : HalfOpen r₁ l)
    (z : Beam r₀ k f)
    (h : Raised r₁ l f ((r₀).price k ((r₀).top k) + ((r₁).dur l:ℤ)))
    (s : Sync x y id₀ L k l) (m : (r₀).zone k ⊆ L) :
    (r₀).top k = (r₁).top l ∧ (r₀).col k = (r₁).col l := by
  have p := forced a b d d' u v w z h s m
  exact ⟨p,determined u v w e e' z h p⟩

theorem same_match (a : Rated x n) (b : Rated y n) (d : k < x.count) (d' : l < y.count)
    (w : Alike r₀ r₁ k l) (z : (r₀).top k = (r₁).top l)
    (h : (x.flags k).2.2.2.1 = (y.flags l).2.2.2.1) : Match x y id₀ k l := by
  refine ⟨fun i => ?_,fun j _ => ⟨j,rfl⟩,fun i => ?_,h⟩
  · change i ∈ (r₁).zone l ↔ i ∈ (r₀).zone k
    rw [w.zone]
  rw [a.names _ d,b.names _ d']
  change ((r₀).top k).val = i.val ↔ ((r₁).top l).val = i.val
  rw [z]

end NR15.Vote
