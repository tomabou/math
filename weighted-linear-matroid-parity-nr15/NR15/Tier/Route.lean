import NR15.Tier.OddBatch

/-!
Projection to original axis numbers. Numeric slot 0 is discarded.
All copies of a repeated white coordinate are *added* at its number,
including copies in illegal choices.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum
open scoped Classical
variable {F W : Type} [Field F] {x : Input F}

structure Numbers (x : Input F) (leg : Y x → B x ⊕ W) (z : B x ⊕ W → ℕ)
    (a : Mem ℕ) : Prop where
  inj : Function.Injective z
  black : ∀ i, z (inl i) = i.val
  white : ∀ j w, leg j = inr w → a (locY x j) = z (inr w)

def destination (leg : Y x → B x ⊕ W) (T : Labels x) : Local T → Option (B x ⊕ W)
  | inl (inl (inl i)) => some (inl i)
  | inl (inl (inr _)) => none
  | inl (inr _) => none
  | inr j => match tag (oldSet T) (white x = true) (leg ∘ indexLeg T) j with
    | inr (some w) => some (inr w)
    | _ => none

def outlet (leg : Y x → B x ⊕ W) (z : B x ⊕ W → ℕ) (T : Labels x) (j : Local T) :=
  (destination leg T j).elim 0 (fun i => z i+1)

theorem outlet_iff {leg : Y x → B x ⊕ W} {z : B x ⊕ W → ℕ}
    (inj : Function.Injective z) (T : Labels x) (j : Local T) (k : B x ⊕ W) :
    outlet leg z T j = z k+1 ↔ destination leg T j = some k := by
  unfold outlet
  cases destination leg T j <;> simp [inj.eq_iff]

theorem outlet_black (leg : Y x → B x ⊕ W) (T : Labels x) (j : Local T) (k : B x) :
    destination leg T j = some (inl k) ↔ j = inl (eRow k) := by
  rcases j with (((i|i)|u)|j)
  · simp [destination,eRow]
  · simp [destination,eRow]
  · simp [destination,eRow]
  · simp only [destination]
    split <;> simp

theorem outlet_white (leg : Y x → B x ⊕ W) (T : Labels x) (j : Parts T) (w : W) :
    destination leg T (inr j) = some (inr w) ↔
      tag (oldSet T) (white x = true) (leg ∘ indexLeg T) j = inr (some w) := by
  simp only [destination]
  split <;> simp_all

theorem read_out [Fintype W] [DecidableEq W] (leg : Y x → B x ⊕ W) {z : B x ⊕ W → ℕ}
    (inj : Function.Injective z) (T : Labels x) (v : Local T → F) (k : B x ⊕ W) :
    gather F (outlet leg z T) v (z k+1) =
      report F (white x) leg (diagram F (copies (oldSet T) (white x) (indexLeg T)) v) k := by
  rw [gather_at,report,LinearMap.comp_apply,uncopy_diagram]
  simp only [outlet_iff inj]
  cases k with
  | inl k =>
    simp only [outlet_black]
    rw [Finset.sum_eq_single (inl (eRow k))]
    · rw [ite_eq_left rfl]; rfl
    · exact fun _ _ e => ite_eq_right e
    · simp
  | inr k =>
    change _ = gather F (tag (oldSet T) (white x = true) (leg ∘ indexLeg T))
      (v ∘ inr) (inr (some k))
    rw [Fintype.sum_sum_type,gather_at]
    have a (j : Rows (B x)) : destination leg T (inl j) ≠ some (inr k) := by
      rcases j with ((_|_)|_) <;> simp [destination]
    simp only [a,ite_false,Finset.sum_const_zero,zero_add,outlet_white,Function.comp_apply]

namespace Layout
variable (y : Layout F)

def sendCol (a : Mem ℕ) (k : ℕ) :=
  if k < 2*black y.x then 0 else
    if k < 2*limit y.x then
      if slot y.x (k-2*black y.x) < black y.x then 0 else a (k-2*black y.x)+1
    else 0

def send (a : Mem ℕ) (r : ℕ) :=
  if r < black y.x then r+1 else if r < rows y.x then 0
    else y.sendCol a (y.decode (r-rows y.x))

namespace Numbering
variable {y} {S : Fin y.n → Labels y.x} {u : Mem Bool} (h : Numbering y S u)
  (i : Fin y.n) {K : Matrix (B y.x) W F} {f : B y.x ⊕ W → F}
  {leg : Y y.x → B y.x ⊕ W}
  (p : Represents y.x K f leg (locY y.x)) {z : B y.x ⊕ W → ℕ} {a : Mem ℕ}
  (t : Numbers y.x leg z a)

include p t in
theorem label (j : Local (S i)) :
    y.send a (h.axis i j).val = outlet leg z (S i) j := by
  cases j with
  | inl r =>
    have k : rowCode r < rows y.x := row_lt _
    simp only [send,axis,k,ite_true]
    rcases r with ((b|b)|_)
    · simp [rowCode,b.isLt,outlet,destination,t.black]
    · simp [rowCode,outlet,destination]
    · simp [rowCode,show ¬2*black y.x < black y.x by omega,outlet,destination]
  | inr j =>
    have g := h.address i j
    have k : ¬rows y.x + y.encode (code (S i) j) < black y.x := by unfold rows; omega
    have l : ¬rows y.x + y.encode (code (S i) j) < rows y.x := by omega
    simp only [send,axis,ite_eq_right k,ite_eq_right l,Nat.add_sub_cancel_left,g.2.1]
    rcases j with (⟨b,c⟩|⟨_,c⟩|j)
    · have w : 2*b.val.val+c.toNat < 2*black y.x := by cases c <;> simp; omega
      cases c <;> simp only [sendCol,code,colCode,w,ite_true,outlet,destination,tag] <;> rfl
    · have e : 2*black y.x ≤ 2*limit y.x := by unfold limit; omega
      cases c <;> simp [sendCol,code,colCode,outlet,destination,tag]
    · let d := indexLeg (S i) j
      have e := p.fits d
      have l : 2*black y.x + locY y.x d < 2*limit y.x := by unfold limit; omega
      simp only [sendCol,code,colCode,Function.comp_apply,
        not_lt.mpr (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left,
        outlet,destination,tag]
      rw [ite_eq_left l]
      change (if slot y.x (locY y.x d) < black y.x then 0 else a (locY y.x d)+1) = _
      cases w : leg d with
      | inl b =>
        have c : slot y.x (locY y.x d) < black y.x := (p.blackSlot _ _ w).trans_lt b.isLt
        simp only [ite_eq_left c]
        rfl
      | inr b =>
        rw [ite_eq_right (not_lt.mpr (p.whiteSlot _ _ w)),t.white _ _ w]
        rfl

end Numbering
end Layout
end NR15.Tier.Builder
