import NR15.Tier.ZiLift
import NR15.Tier.ZhEmbed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill
open Postorder.Split Contacts.Remap
open NR15.Radius
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k o t m b l r : ℕ}
  {x y : Refill.File F} {vs ws : Fast.Ranges} {marks : Mem Bool} {μ : Fin n → Prop}
  {i j : Fin n} {δ : ℤ} {v : Fast.Totals} {earliest : Mem ℕ}
  {root : Fin n → Fin n} {H H' : Form F (Fin n → F)} {color : Fin n → Bool}
  {ι : Type*} {T : ι → ℝ}
variable [NeZero n]
local notation "R" => Old.route root x H
local notation "S" => Old.route root y H'
local notation "dv" => Prod.fst vs
local notation "ks" => cut dv k
local notation "ke" => cut dv (k+1)


open NR15.Filtered NR53.Repair.Actual.Sparse
variable {a : ℕ} {sel : Mem Bool} {f : ℕ → Prop} {u : Route F n (Fin n)} {masks : Masks}

open NR15.Log


theorem lifted (h : Sparse.Listed n a x vs) (w : r = n ∨ r = a) :
    Lifted r (looseMatrix u (R) x.count (checkpoints ws.1) μ δ)
      (chain (shearAt (R)) (restricted u (R) ws μ δ r) x.count) := by
  let q := looseRow u (R) (checkpoints ws.1) μ δ
  suffices ∀ k ≤ x.count,
    Lifted r (chain (shearAt (R)) q k) (chain (shearAt (R)) (restricted u (R) ws μ δ r) k)
    from this _ le_rfl
  intro k p
  induction k with
  | zero => exact Lifted.skip
  | succ k ih =>
    have d := ih (Nat.le_of_succ_le p)
    by_cases b : q k
    · rw [taken b,Filtered.chain,
        show (restricted u (R) ws μ δ r k) = (((R).top k).val < r) from
        propext ⟨And.right,fun s => ⟨b,s⟩⟩]
      apply d.mul
      rw [Subsingleton.elim (Classical.propDecidable (((R).top k).val < r))
        (inferInstance : Decidable (((R).top k).val < r))]
      unfold shearAt
      apply lift_shear
      intro i f
      rcases w with rfl|rfl
      · exact iff_of_true i.isLt (Fin.isLt _)
      have g := h.support k p i f
      exact ⟨fun d => of_decide_eq_true (g.symm.trans (decide_eq_true d)),
        fun d => of_decide_eq_true (g.trans (decide_eq_true d))⟩
    rw [skipped b,skipped (A:=restricted u (R) ws μ δ r) (fun e => b e.1)]
    exact d

structure Usable (n r : ℕ) [NeZero n] (δ : ℤ) (A : Matrix (Fin n) (Fin n) F)
    (z : Log.Book F) : Prop where
  valid : Valid n z
  maps : Lifted r A (product n z)
  count : z.1 ≤ r * (8*δ+10).toNat

theorem Correct.ready (v : Correct u (R) ws μ δ x.count masks)
    (h : Sparse.Listed n a x vs) (d : r ≤ n) (w : r = n ∨ r = a)
    (g : ∀ i, ((Radius.loose u (R) x.count (checkpoints ws.1) μ δ i).card:ℤ) ≤ 8*δ+10) :
    Usable n r δ (looseMatrix u (R) x.count (checkpoints ws.1) μ δ)
      (collect x vs masks r) := by
  obtain ⟨b,c,e⟩ := v.sparse h d w g
  exact ⟨b,c.symm ▸ lifted h w,e⟩

end NR15.Ruler
