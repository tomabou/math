import NR15.Tier.WqVote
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

variable [NeZero n]

def rank (x : Refill.File F) (n : ℕ) := archived (orderTag n x.tape) (Function.Embedding.refl _)

structure Rated (x : Refill.File F) (n : ℕ) [NeZero n] : Prop where
  fair : Restitch.Ordering x n (rank x n)
  wins : Better x n (rank x n)
  names : ∀ k < x.count, (x.flags k).1 = (pin n x.tape k).val

theorem rating (v : Played (orderTag n x.tape) Set.univ π)
    (u : ∀ i, π i = x.table.2 i.val)
    (r : ∀ k < x.count, (x.flags k).1 = (pin n x.tape k).val) : Rated x n := by
  let e := Function.Embedding.refl (Fin n)
  have t : Crop.Slots e (orderTag n x.tape) (Refill.tag x n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ h => h,
      fun _ _ _ => rfl⟩
  have d : Set.univ ⊆ Set.range e := fun i _ => ⟨i,rfl⟩
  exact ⟨v.ordering t d (fun i _ => (u i).symm),better v t d (fun i _ => (u i).symm),r⟩

theorem rank_zero (x : Refill.File F) (i : Fin n) : rank x n 0 i = i.val :=
  tab_in 0 id i.isLt

def High (x : Refill.File F) (k : ℕ) (i j : Fin n) :=
  extent x n i k ≤ extent x n j k ∧ (extent x n i k = extent x n j k →
    (favored x n i k → favored x n j k) ∧
    ((favored x n i k ↔ favored x n j k) → rank x n k i ≤ rank x n k j))

theorem Rated.prefers (v : Rated x n) (h : k < x.count)
    (w : pin n x.tape k = j)
    (m : i ∈ area n x.tape k)
    (d : x.price n k i = x.price n k j)
    (c : Old.delta n x.tape k i ≠ 0) (e : i ≠ j) :
    High x k i j := by
  have u : (orderTag n x.tape).col k i = x.vectors k i.val :=
    rectangle_in x.vectors h i.isLt
  refine v.wins k h j ((v.names k h).trans (congrArg Fin.val w)) i m d ?_
  simp [Old.delta,Wedge.offset,u,w,axis,Pi.single_apply,e,Ne.symm e] at c
  exact c

theorem High.antisymm (v : Rated x n) (h : k ≤ x.count)
    (u : High x k i j) (b : High x k j i) : i = j := by
  have q := le_antisymm u.1 b.1
  have a := u.2 q
  have t := b.2 q.symm
  exact v.fair.inj _ h (le_antisymm (a.2 ⟨a.1,t.1⟩) (t.2 ⟨t.1,a.1⟩))

end NR15.Vote
