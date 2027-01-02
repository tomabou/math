import NR15.Tier.WxState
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

variable {Z : Set (Fin m)}

variable [NeZero n] [NeZero m]

variable {R : ℕ → ℕ → Prop}
local notation "L₀" => Old.area n (Refill.File.tape x)
local notation "L₁" => Old.area m (Refill.File.tape y)
local notation "s₀" => Old.pin n (Refill.File.tape x)
local notation "s₁" => Old.pin m (Refill.File.tape y)
local notation "m₀" => Old.basis n (Refill.File.tape x)
local notation "m₁" => Old.basis m (Refill.File.tape y)
local notation "f₀" => Old.delta n (Refill.File.tape x)
local notation "f₁" => Old.delta m (Refill.File.tape y)

structure SameStep (x y : Refill.File F) (e : Fin m ↪ Fin n) (k l : ℕ)
    [NeZero n] [NeZero m] : Prop where
  head : Old.pin n x.tape k = e (Old.pin m y.tape l)
  col : ∀ i, Old.delta n x.tape k (e i) = Old.delta m y.tape l i

theorem States.combine (u : States x y e Z k l)
    (a : RowFacts x n k) (b : RowFacts y m l)
    (h : k < x.count) (d : l < y.count)
    (g : L₀ k = e '' L₁ l) (p : L₁ l ⊆ Z)
    (v : (x.flags k).2.2.2.1 = (y.flags l).2.2.2.1)
    (r : SameStep x y e k l) :
    States x y e Z (k+1) (l+1) := by
  have q : Match x y e k l := by
    refine ⟨?_,?_,?_,v⟩
    · intro i
      change i ∈ L₁ l ↔ e i ∈ L₀ k
      rw [g,Set.mem_image]
      exact ⟨fun t => ⟨_,t,rfl⟩,fun ⟨j,w,f⟩ => e.injective f ▸ w⟩
    · intro j t
      obtain ⟨i,_,rfl⟩ := g.subset t
      exact ⟨_,rfl⟩
    intro i
    rw [a.name,b.name,r.head,Fin.val_inj,Fin.val_inj,e.injective.eq_iff]
  refine ⟨u.toSync.step h d q,?_⟩
  intro z i s
  rw [file_next,file_next,u.rows _ _ s,r.head]
  simp only [e.injective.eq_iff]
  congr 1
  by_cases t : i = s₁ l
  · rw [ite_eq_left t,ite_eq_left t,dotProduct,dotProduct]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro j c
      have w : f₀ k j = 0 := by
        by_contra r
        obtain ⟨i,_,rfl⟩ := g.subset (a.support _ r)
        exact c ⟨_,rfl⟩
      rw [w,zero_mul]
    intro j
    rw [r.col]
    by_cases x : f₁ l j = 0
    · rw [x,zero_mul,zero_mul]
    rw [u.rows _ j (p (b.support _ x))]
  rw [ite_eq_right t,ite_eq_right t]

end NR15.Vote
