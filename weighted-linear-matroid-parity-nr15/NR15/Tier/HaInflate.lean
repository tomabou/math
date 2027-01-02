import NR15.Tier.ZiLift
import NR53.TieLabBlockExtend
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Phys Front NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {ι : Type*} {T : ι → ℝ}


theorem trivial_block : Block U (1 : Matrix (Fin n) (Fin n) F) := by
  intro i j h
  simp at h

theorem inflate_one (e : Fin m ↪ Fin n) :
    inflate e (1 : Matrix (Fin m) (Fin m) F) = 1 :=
  (inflate_block _ _).recover trivial_block ((inflate_slice _ _).trans (slice_id _).symm)

theorem inflate_mul (e : Fin m ↪ Fin n) (X Y : Matrix (Fin m) (Fin m) F) :
    inflate e (X*Y) = inflate e X * inflate e Y := by
  refine (inflate_block _ _).recover ((inflate_block _ _).same (inflate_block _ _)) ?_
  rw [(inflate_block _ _).slice,inflate_slice,inflate_slice,inflate_slice]

theorem block_change (i : Fin n) (h : i ∈ U) (q : ∀ j, x j ≠ 0 → j ∈ U) :
    Block U (changeAt i x) := by
  rw [Block,changeAt,add_sub_cancel_left]
  intro j k t
  rw [Matrix.vecMulVec_apply] at t
  have s := left_ne_zero_of_mul t
  have b := right_ne_zero_of_mul t
  by_cases p : k = i
  · exact ⟨q _ s,p.symm ▸ h⟩
  exact (b (Pi.single_eq_of_ne p _)).elim

theorem inflate_change (h : ∀ i, x (e i) = w i) (q : ∀ j, x j ≠ 0 → j ∈ Set.range e) :
    inflate e (changeAt v w) = changeAt (e v) x := by
  refine (inflate_block _ _).recover (block_change _ ⟨_,rfl⟩ q) ?_
  rw [inflate_slice]
  ext i j
  simp [changeAt,Matrix.vecMulVec_apply,Matrix.one_apply,Pi.single_apply,h,e.injective.eq_iff]

theorem inflate_chain (A : ℕ → Matrix (Fin n) (Fin n) F)
    (X : ℕ → Matrix (Fin m) (Fin m) F) (p q : ℕ → Prop)
    (d : ∀ k < l, p k ↔ q k) (h : ∀ k < l, p k → inflate e (X k) = A k) :
    inflate e (chain X p l) = chain A q l := by
  induction l with
  | zero => exact inflate_one _
  | succ l ih =>
    have t := ih (fun _ g => d _ (Nat.lt_succ_of_lt g)) (fun _ g => h _ (Nat.lt_succ_of_lt g))
    by_cases b : p l
    · rw [taken b,taken ((d _ (Nat.lt_succ_self _)).mp b),inflate_mul,t,h l (Nat.lt_succ_self _) b]
    rw [skipped b,skipped ((d _ (Nat.lt_succ_self _)).not.mp b),t]

end NR15.Log
