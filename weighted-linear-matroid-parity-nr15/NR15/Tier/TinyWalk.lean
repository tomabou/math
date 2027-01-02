import NR15.Tier.TinyRun
import NR53.PaidWhile
import NR15.Run.Compile

/-! Backward evaluation needs one scalar accumulator for each
coordinate, and one bisection per charged run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Tiny
open NR53 NR53.Phys NR53.Front
variable {F : Type} [Field F]

abbrev State (F : Type) := (Lane F × Lane F) × ℕ × F × F
def shear (z : State F) (r : ℕ) : State F :=
  let x := z.1.1
  let y := z.1.2
  let b := z.2.1
  let s := z.2.2
  (z.1,r,s.1-s.2*(total y b-total y r),s.2-s.1*(total x b-total x r))
def more (z : State F) := decide (0 < z.2.1)
def next (z : State F) := if more z then shear z (cut z.1.1 z.1.2 z.2.1) else z
def result (z : State F) := next^[z.2.1] z

structure Fit (z : State F) : Prop where
  left : Paired z.1.1 z.1.2 z.2.1
  right : Paired z.1.2 z.1.1 z.2.1

variable {z : State F}

theorem fixed (t : more z = false) (k : ℕ) : next^[k] z = z :=
  Function.iterate_fixed (by rw [next,ite_eq_right (by simp [t])]) k

theorem Fit.next (h : Fit z) (e : more z = true) :
    Fit (Tiny.next z) ∧ (Tiny.next z).2.1 < z.2.1 ∧
    count (Tiny.next z).1.1 (Tiny.next z).1.2 (Tiny.next z).2.1 < count z.1.1 z.1.2 z.2.1 := by
  have m := diminish h.left h.right (of_decide_eq_true e)
  rw [Tiny.next,ite_eq_left e]
  exact ⟨⟨h.left.restrict m.1.le,h.right.restrict m.1.le⟩,m⟩

theorem Fit.enough {z : State F} (h : Fit z) (k : ℕ) (t : z.2.1 ≤ k) :
    Tiny.next^[k] z = result z := by
  cases e : more z
  · exact (fixed e _).trans (fixed e _).symm
  obtain ⟨g,l,_⟩ := h.next e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [Function.iterate_succ_apply,g.enough k (by omega)]
  have m : z.2.1 = (z.2.1-1)+1 := by omega
  rw [show result z = Tiny.next^[z.2.1 - 1] (Tiny.next z) by
    rw [result,← Function.iterate_succ_apply,Nat.succ_eq_add_one,← m]]
  exact (g.enough (z.2.1-1) (by omega)).symm
termination_by z.2.1

theorem Fit.step (h : Fit z) (e : more z = true) : result z = result (Tiny.next z) := by
  obtain ⟨g,l,_⟩ := h.next e
  exact (h.enough (z.2.1+1) (by omega)).symm.trans
    ((Function.iterate_succ_apply ..).trans (g.enough _ l.le))

variable {f g : ℕ → F}

def dot (z : State F) (a b : F) := z.2.2.1 * a + z.2.2.2 * b

theorem Fit.evaluate {z : State F} (h : Fit z) (t : Rec z.1.1 f g z.2.1) (s : Rec z.1.2 g f z.2.1) :
    dot (result z) (f 0) (g 0) = dot z (f z.2.1) (g z.2.1) := by
  by_cases e : more z = true
  · obtain ⟨a,l,_⟩ := h.next e
    have r : (Tiny.next z).1 = z.1 := by rw [Tiny.next,ite_eq_left e];rfl
    have t₁ : Rec (Tiny.next z).1.1 f g (Tiny.next z).2.1 := by
      rw [r]
      exact ⟨fun _ w => t.step _ (w.trans l)⟩
    have t₂ : Rec (Tiny.next z).1.2 g f (Tiny.next z).2.1 := by
      rw [r]
      exact ⟨fun _ w => s.step _ (w.trans l)⟩
    rw [h.step e,a.evaluate t₁ t₂]
    obtain ⟨u,v⟩ := replay h.left h.right (of_decide_eq_true e) t s
    rw [u,v,Tiny.next,ite_eq_left e]
    simp only [dot,shear]
    ring
  have d : z.2.1 = 0 := by simp [more] at e;exact e
  rw [result,d,Function.iterate_zero_apply]
termination_by z.2.1

end NR15.Tier.Tiny
