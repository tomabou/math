import NR15.Tier.WxJoin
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

structure Agreement (x y : Refill.File F) (e : Fin m ↪ Fin n) (R : ℕ → ℕ → Prop)
    [NeZero n] [NeZero m] : Prop where
  pairs : Braid (Old.area n x.tape) (Old.area m y.tape) x.count y.count e R
  unique : Single R
  old : ∀ k < x.count, RowFacts x n k
  fresh : ∀ l < y.count, RowFacts y m l
  length : ∀ ⦃k l⦄, R k l → (x.flags k).2.2.2.1 = (y.flags l).2.2.2.1
  leaf : ∀ ⦃k l⦄, R k l → ∀ i ∈ Old.area m y.tape l, x.table.2 (e i).val = y.table.2 i.val

theorem Agreement.all (v : Agreement x y e R)
    (u : ∀ ⦃k l⦄, R k l → States x y e (L₁ l) k l → SameStep x y e k l)
    (k l) (p : R k l) : States x y e (L₁ l) k l ∧ SameStep x y e k l := by
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    suffices h : States x y e (L₁ l) k l from ⟨h,u p h⟩
    obtain ⟨a,b⟩ := v.pairs.valid p
    refine v.pairs.pair (I:=fun a b => States x y e (L₁ l) a b) v.unique p
      (States.zero (v.pairs.order p) (v.leaf p)) ?_ ?_ ?_
    · intro i y j _ h s
      have t := y.trans a
      exact s.left t (v.old _ t) h
    · intro i _ j z h s
      have t := z.trans b
      exact s.right t (v.fresh _ t) h
    intro i z j d r m q
    have e₁ := z.trans a
    have e₂ := d.trans b
    exact q.combine (v.old _ e₁) (v.fresh _ e₂) e₁ e₂ (v.pairs.area r) m (v.length r)
      (ih i z j r).2

theorem accord (a : Rated x n) (b : Rated y m)
    (d : k < x.count) (w : l < y.count) (r : L₀ k = e '' L₁ l)
    (u : Sync x y e (L₁ l) k l) (h₀ : h ∈ L₁ l) (g : s₀ k = e h) (j : s₁ l ∈ L₁ l)
    (p : h ≠ s₁ l → x.price n k (s₀ k) = x.price n k (e (s₁ l)) ∧
      f₀ k (e (s₁ l)) ≠ 0 ∧ f₁ l h ≠ 0) : h = s₁ l := by
  by_contra v
  obtain ⟨s,t,q⟩ := p v
  have z : e (s₁ l) ≠ s₀ k := by rw [g]; exact fun a => v (e.injective a).symm
  have m := a.prefers d rfl (r.symm.subset ⟨_,j,rfl⟩) s.symm t z
  rw [g] at m s
  rw [u.price _ h₀,u.price _ j] at s
  have x := b.prefers w rfl h₀ s q v
  exact v (x.antisymm b w.le ((u.high j h₀).mp m))

end NR15.Vote
