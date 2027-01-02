import NR15.Tier.WpFocus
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


open NR53.Repair.Actual.Forest
theorem enum_mono (n : ℕ) (f : ℕ → Bool) (i j : ℕ) (a : i < j) (b : j < (enumerate f n).1) :
    (enumerate f n).2 i < (enumerate f n).2 j := by
  induction n with
  | zero => exact (Nat.not_lt_zero j b).elim
  | succ n ih =>
    have d : enumerate f (n+1) = if f n then pushId n (enumerate f n) else enumerate f n := rfl
    rw [d] at b ⊢
    by_cases u : f n = true
    · rw [ite_eq_left u] at b ⊢
      change j < (enumerate f n).1 + 1 at b
      have g : i < (enumerate f n).1 := by omega
      simp only [pushId,store_other _ _ g.ne]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with t|t
      · rw [t,store_same]
        exact ((enumerate_spec f n).valid i g).1
      rw [store_other _ _ t.ne]
      exact ih t
    rw [ite_eq_right u] at b ⊢
    exact ih b

theorem roster_mono {w lit : Mem Bool} {a : ℕ} (v : Ranked (roster n w lit) w lit e)
    (s : ∀ i : Fin n, lit i.val = true ↔ i.val < a) : StrictMono e := by
  intro i j t
  let f := fun k => w k && lit k
  let g := fun k => w k && !lit k
  let d := enumerate f n
  let h := enumerate g n
  have u (i) : (Restart.concat d h).2 i.val = (e i).val := v.index.forward i
  have b : d.1 + h.1 = m := v.size
  have q : i.val < j.val := t
  have j' := j.isLt.trans_eq b.symm
  by_cases x : j.val < d.1
  · change (e i).val < (e j).val
    rw [← u,← u,Restart.concat_at _ _ (q.trans j'),Restart.concat_at _ _ j',
      ite_eq_left (q.trans x),ite_eq_left x]
    exact enum_mono n f _ _ q x
  have c (i : Fin m) : i.val < d.1 ↔ (e i).val < a := (v.row i).trans (s _)
  by_cases y : i.val < d.1
  · exact ((c i).mp y).trans_le (not_lt.mp (mt (c j).mpr x))
  change (e i).val < (e j).val
  rw [← u,← u,Restart.concat_at _ _ (q.trans j'),Restart.concat_at _ _ j',
    ite_eq_right y,ite_eq_right x]
  have z : j.val - d.1 < h.1 := by omega
  exact enum_mono n g _ _ (by omega) z

end NR15.Vote
