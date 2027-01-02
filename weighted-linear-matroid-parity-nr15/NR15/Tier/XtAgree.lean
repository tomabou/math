import NR15.Canopy.Trim
import NR15.Tier.XtBraid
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


theorem Rated.facts (a : Rated x n) (r : RunsTo r₀ color x.count)
    (b : k < x.count) : RowFacts x n k :=
  ⟨a.names _ b,(r _ b).held,fun i h => ((r _ b).support i h).1⟩

theorem matched (s : s₀) (a : Rated x n) (b : Rated y n)
    (w : Canopy.Sorted n x.tape) (p : Canopy.Sorted n y.tape) :
    Agreement x y id₀ z₀ := by
  refine ⟨s.braid w p,s.single,fun _ e => a.facts s.old e,fun _ e => b.facts s.coat.final e,?_,?_⟩
  · intro k o v
    have z := s.dur v
    have t := (s.old k v.old).positive
    change (x.flags k).2.2.2.1.toNat = (y.flags o).2.2.2.1.toNat at z
    change 0 < (x.flags k).2.2.2.1.toNat at t
    omega
  intro k o v i h
  have e : i ∈ (r₁).zone o := h
  exact (s.prices v (v.zone.symm ▸ e)).1

theorem matching (s : s₀) (a : Rated x n) (b : Rated y n)
    (w : Canopy.Sorted n x.tape) (p : Canopy.Sorted n y.tape)
    (old_lo : ∀ k < x.count, HalfOpen r₀ k) (new_lo : ∀ l < y.count, HalfOpen r₁ l)
    (v : z₀ k l) :
    States x y id₀ (L₁ l) k l ∧ SameStep x y id₀ k l :=
  (matched s a b w p).exact a b s.old s.coat.final old_lo new_lo
    (fun _ _ r => s.evidence r) k l v

end NR15.Vote
