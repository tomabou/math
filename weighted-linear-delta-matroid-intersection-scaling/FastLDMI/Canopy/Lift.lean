import FastLDMI.Canopy.Deposit

/-! # A proof-only change of coordinates for the branch equations -/
open Matrix
open scoped Matrix
open Sum Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {T I K W : Type} [DecidableEq T] [DecidableEq I] [DecidableEq W] {k : ℕ}
  [Fintype T] [Fintype I] [Field K] {S : Chart T I K} {U : Finset (Axes T I)}
  {s : Fin k → Event (Axes T I) K} (d : Slot W k) (w : Unroll.Path (plant S) U s)
  {i j : I ⊕ I} {a : Fin k} {t : ℕ}
noncomputable section

def shift (t : ℕ) := w.L t * (w.L 0)⁻¹

theorem shift_same (p : Alt S.mat) : shift w 0 = 1 :=
  mul_nonsing_inv _ ((w.valid 0).unit p)

theorem shift_later (a : Fin k) :
    shift w (a.val+1) = Polar.fan (s a).hub (s a).row * shift w a := by
  rw [shift,shift,(w.step a).matrix,Matrix.mul_assoc]

theorem shift_block (t : ℕ) (l : t ≤ k) : Polar.LocalTo (w.x t).m (shift w t) :=
  (w.valid t).block.mul (fun _ _ h => w.later ((w.valid 0).block.inv h) (Nat.zero_le _) l)

def lift (i : I ⊕ I) : Axes W I → K
  | inl h => match d.decode h with
    | some a => shift w (a.val+1) (s a).hub (inr i)
    | none => 0
  | inr j => LDMI.basis i j

theorem lift_at (p : Alt S.mat) (t : ℕ) (l : t ≤ k) (i j : I ⊕ I) :
    lift d w i (ptr d s t j) = shift w t (inr j) (inr i) := by
  induction t with
  | zero => simp [ptr,lift,shift_same w p,one_apply,LDMI.basis]
  | succ t ih =>
    let a : Fin k := ⟨t,l⟩
    rw [ptr_succ d s a]
    split
    next h =>
      rw [lift,d.read]
      simp only [h]
      rfl
    next h =>
      rw [shift_later w a,other_row h]
      exact ih (by omega)

include w in
theorem row_term (a : Fin k) (i : T) : (s a).row (inl i) = 0 := by
  by_contra z
  exact (w.step a).ordinary (inl i) ((w.step a).mask z) rfl

theorem branch_formula (a : Fin k) (i : I ⊕ I) :
    lift d w i (inl (d.key a)) =
      ∑ j : I ⊕ I, (s a).row (inr j) * shift w a.val (inr j) (inr i) := by
  rw [lift,d.read]
  dsimp only
  rw [shift_later,Matrix.mul_apply,Polar.fan,updateRow_self,Fintype.sum_sum_type]
  simp [row_term w]

variable [Fintype W]

theorem lifted (p : Alt S.mat) : Cone.Lift (coeff d s) (lift d w) := by
  refine ⟨tri d s,fun _ _ => rfl,?_⟩
  intro i h
  cases e : d.decode h with
  | none => simp [lift,coeff,e]
  | some a =>
    rw [← (d.lookup ..).mp e,branch_formula]
    have g : (∑ x ∈ univ.image (ptr d s a.val), coeff d s (d.key a) x * lift d w i x) =
        ∑ x, coeff d s (d.key a) x * lift d w i x := by
      refine sum_subset (subset_univ _) ?_
      intro x _ q
      by_cases z : coeff d s (d.key a) x = 0
      · rw [z,zero_mul]
      obtain ⟨b,j,m,rfl,_⟩ := coeff_nz d s z
      have h := d.injective m
      subst b
      exact (q (mem_image_of_mem _ (mem_univ _))).elim
    rw [← g,sum_image (ptr_inj d s _).injOn]
    simp only [coeff_key,lift_at d w p a.val a.isLt.le]

end
end FastLDMI.Harvest
