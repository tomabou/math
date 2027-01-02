import NR15.Tier.ZeTerm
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


def sliceCol (n : ℕ) (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) (k : ℕ) :=
  point n x vs sel k (blockSize vs.1 k)

theorem part (h : Sparse.Listed n a x vs) (p : k < vs.1.1) (e : b ≤ blockSize dv k)
    (g : ∀ o < x.count, sel o = true ↔ f o) :
    chain (shearAt (R)) f (ks+b) =
      chain (shearAt (R)) f ks * changeAt (pivotAt n x vs k) (point n x vs sel k b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero,point_zero,change_zero,mul_one]
  | succ b ih =>
    have t : b < blockSize dv k := e
    obtain ⟨d,w⟩ := h.around p t
    have s : Old.delta n x.tape (ks+b) (pivotAt n x vs k) = 0 := by
      rw [← d]; exact h.off _ w
    rw [← Nat.add_assoc,chain,ih t.le,point_step h p t,← g _ w]
    by_cases y : sel (ks+b) = true
    · simp only [y,ite_true]
      rw [mul_assoc,show shearAt (R) (ks+b) =
        changeAt (pivotAt n x vs k) (Old.delta n x.tape (ks+b)) by
          unfold shearAt;rw [← d];rfl, change_comp _ _ s]
    simp [y]

theorem block_eq (h : Sparse.Listed n a x vs) (p : k < vs.1.1)
    (g : ∀ o < x.count, sel o = true ↔ f o) :
    chain (shearAt (R)) f ke = chain (shearAt (R)) f ks *
      changeAt (pivotAt n x vs k) (sliceCol n x vs sel k) := by
  rw [← h.endAt p]
  exact part h p le_rfl g

theorem event (h : Sparse.Listed n a x vs) (p : k < vs.1.1)
    (w : sliceCol n x vs sel k i ≠ 0) :
    let o := vs.2.2 k i.val
    ks ≤ o ∧ o < ke ∧ sel o = true ∧ Old.delta n x.tape o i ≠ 0 ∧
    sliceCol n x vs sel k i = Old.delta n x.tape o i ∧
    Old.pin n x.tape o = pivotAt n x vs k := by
  unfold sliceCol point term at w ⊢
  dsimp only at w ⊢
  rw [h.endAt p] at w ⊢
  split at w
  · exact (w rfl).elim
  next s =>
    split at w
    next e =>
      split at w
      next y =>
        have z := h.value (e.trans_le (h.good.partition.upper p)) i
        simp only [ite_eq_right s,ite_eq_left e,ite_eq_left y]
        exact ⟨le_of_not_gt s,e,y,z ▸ w,z,h.pin p (le_of_not_gt s) e⟩
      exact (w rfl).elim
    exact (w rfl).elim

end NR15.Ruler
